module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Pacaud, Michel Schanen, Sungho
   Shin, Daniel Adrian Maldonado, Mihai Anitescu, "Parallel Interior-Point Solver for
   Block-Structured Nonlinear Programs on SIMD/GPU Architectures", arXiv:2301.04869,
   https://arxiv.org/abs/2301.04869. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Linarith

/-!
# Block-Structured Nonlinear Programs, Slack Standard Form, and Extended Lagrangian

Formalization of Section 2.1 (and first- and second-order block derivative decompositions from
Section 2.2) of Pacaud, Schanen, Shin, Maldonado, and Anitescu, *"Parallel Interior-Point Solver
for Block-Structured Nonlinear Programs on SIMD/GPU Architectures"* (`arXiv:2301.04869`,
2023-01-12) inside `namespace Papers.arxiv_2301_04869`:

1. **Block-structured NLP (`BlockNLP`) and formulations**:
   - `BlockNLP`: smooth `C^2` scenario objectives `obj i : (Fin nx → ℝ) × (Fin nu → ℝ) → ℝ`,
     equality constraints `eqCon i`, and inequality constraints `ineqCon i`.
   - `BlockNLP.originalProgram`: direct formulation `\eqref{eq:originalproblem}` on
     `EuclideanSpace ℝ (BlockFullVar N nx nu)` with nonnegativity bounds `0 ≤ x_i`, `0 ≤ u`,
     equalities `g_i(x_i, u) = 0`, and inequalities `-h_i(x_i, u) ≥ 0`.
   - `BlockNLP.IsReplicatedFeasible` and `replicated_feasible_iff_original`: separable primal
     decomposition equivalence via local control copies `u_i = u`.
   - `BlockNLP.slackedProgram`, `slacked_feasible_iff_original`, and
     `slacked_isMinOn_iff_original`: slack standard form `\eqref{eq:slackedproblem}` with
     `s_i ≥ 0` and `h_i(x_i, u) + s_i = 0`, proved equivalent to `originalProgram` at both
     feasibility and global minimization levels.
2. **Extended Lagrangian, Jacobians, and Hessian**:
   - `BlockNLP.lagrangian` (`\eqref{eq:lagrangian}`), proved equal to
     `Optimization.NonlinearProgram.lagrangian` under sign-flipped equality multipliers.
   - `BlockNLP.eqJacobian` (`G`), `BlockNLP.ineqJacobian` (`H`), and
     `BlockNLP.lagrangianHessian` (`W`), together with their explicit block-angular decompositions
     (`G_x^i, G_u^i, H_x^i, H_u^i, W_{x_i x_i}, W_{x_i u}, W_{u x_i}, W_{uu}`) and symmetry
     `isSymm_lagrangianHessian` via `Optimization.hessianMatrix_isSymm`.

## Main declarations

- `BlockFullVar`, `BlockSlackVar`, `packXU`, `unpackX`, `unpackU`, `packXUS`, `unpackSlackX`,
  `unpackSlackU`, `unpackSlackS`, `pairXUCLM`, `pairSlackXUCLM`, `euclideanSpace_single_apply`.
- `BlockNLP`, `BlockNLP.originalProgram`, `BlockNLP.IsReplicatedFeasible`,
  `BlockNLP.replicated_feasible_iff_original`, `BlockNLP.slackedProgram`,
  `BlockNLP.slacked_feasible_iff_original`, `BlockNLP.slacked_isMinOn_iff_original`.
- `BlockNLP.lagrangian`, `BlockNLP.lagrangian_eq_nonlinearProgram`, `BlockNLP.eqJacobian`,
  `BlockNLP.ineqJacobian`, `BlockNLP.lagrangianHessian`, `BlockNLP.isSymm_lagrangianHessian`,
  `BlockNLP.eqJacobian_block`, `BlockNLP.ineqJacobian_block`, `BlockNLP.lagrangianHessian_block`.

## Source correspondence

- `main.tex` (`arXiv:2301.04869`, Sections 2.1–2.2, lines 193–406):
  - Eq. `\eqref{eq:state_equation}` & `\eqref{eq:originalproblem}`: `BlockNLP.originalProgram`.
  - Lines 247–250 (replicated controls): `BlockNLP.IsReplicatedFeasible`,
    `replicated_feasible_iff_original`.
  - Eq. `\eqref{eq:slackedproblem}`: `BlockNLP.slackedProgram`, `slacked_feasible_iff_original`,
    `slacked_isMinOn_iff_original`.
  - Eq. `\eqref{eq:lagrangian}` & extended derivatives: `BlockNLP.lagrangian`,
    `BlockNLP.eqJacobian`, `BlockNLP.ineqJacobian`, `BlockNLP.lagrangianHessian`,
    `BlockNLP.isSymm_lagrangianHessian`, `BlockNLP.eqJacobian_block`, `BlockNLP.ineqJacobian_block`,
    `BlockNLP.lagrangianHessian_block`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_04869

open Matrix Optimization
open scoped BigOperators

/-! ### 1. Index Types, Coordinate Maps, and Block-Structured NLP Record -/

section IndexHelpers

/-- Primal index `(Fin N × Fin nx) ⊕ Fin nu` separating scenario states `(x_1, …, x_N)` from the
shared control `u`. -/
abbrev BlockFullVar (N nx nu : ℕ) : Type :=
  (Fin N × Fin nx) ⊕ Fin nu

/-- Slacked primal index `(Fin N × Fin nx) ⊕ Fin nu ⊕ (Fin N × Fin m)` separating states `x`,
shared control `u`, and inequality slacks `s`. -/
abbrev BlockSlackVar (N nx nu m : ℕ) : Type :=
  (Fin N × Fin nx) ⊕ Fin nu ⊕ (Fin N × Fin m)

/-- Pack `(x, u) : (Fin N → Fin nx → ℝ) × (Fin nu → ℝ)` into `BlockFullVar N nx nu → ℝ`. -/
def packXU {N nx nu : ℕ} (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ) :
    BlockFullVar N nx nu → ℝ :=
  Sum.elim (Function.uncurry x) u

@[simp, grind =] lemma packXU_inl {N nx nu : ℕ} (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ)
    (i : Fin N) (j : Fin nx) : packXU x u (Sum.inl (i, j)) = x i j := rfl

@[simp, grind =] lemma packXU_inr {N nx nu : ℕ} (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ)
    (k : Fin nu) : packXU x u (Sum.inr k) = u k := rfl

/-- Extract scenario state vector `x_i : Fin nx → ℝ` from `w : BlockFullVar N nx nu → ℝ`. -/
def unpackX {N nx nu : ℕ} (w : BlockFullVar N nx nu → ℝ) (i : Fin N) : Fin nx → ℝ :=
  fun j ↦ w (Sum.inl (i, j))

/-- Extract shared control vector `u : Fin nu → ℝ` from `w : BlockFullVar N nx nu → ℝ`. -/
def unpackU {N nx nu : ℕ} (w : BlockFullVar N nx nu → ℝ) : Fin nu → ℝ :=
  fun k ↦ w (Sum.inr k)

@[simp, grind =] lemma unpackX_apply {N nx nu : ℕ} (w : BlockFullVar N nx nu → ℝ)
    (i : Fin N) (j : Fin nx) : unpackX w i j = w (Sum.inl (i, j)) := rfl

@[simp, grind =] lemma unpackU_apply {N nx nu : ℕ} (w : BlockFullVar N nx nu → ℝ) (k : Fin nu) :
    unpackU w k = w (Sum.inr k) := rfl

@[simp] lemma packXU_unpack {N nx nu : ℕ} (w : BlockFullVar N nx nu → ℝ) :
    packXU (unpackX w) (unpackU w) = w := by
  ext (⟨i, j⟩ | k) <;> rfl

@[simp] lemma unpackX_packXU {N nx nu : ℕ} (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ) :
    unpackX (packXU x u) = x := rfl

@[simp] lemma unpackU_packXU {N nx nu : ℕ} (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ) :
    unpackU (packXU x u) = u := rfl

/-- Pack `(x, u, s)` into `BlockSlackVar N nx nu m → ℝ`. -/
def packXUS {N nx nu m : ℕ} (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ)
    (s : Fin N → Fin m → ℝ) : BlockSlackVar N nx nu m → ℝ :=
  Sum.elim (Function.uncurry x) (Sum.elim u (Function.uncurry s))

@[simp, grind =] lemma packXUS_inl {N nx nu m : ℕ} (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ)
    (s : Fin N → Fin m → ℝ) (i : Fin N) (j : Fin nx) :
    packXUS x u s (Sum.inl (i, j)) = x i j := rfl

@[simp, grind =] lemma packXUS_inr_inl {N nx nu m : ℕ} (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ)
    (s : Fin N → Fin m → ℝ) (k : Fin nu) :
    packXUS x u s (Sum.inr (Sum.inl k)) = u k := rfl

@[simp, grind =] lemma packXUS_inr_inr {N nx nu m : ℕ} (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ)
    (s : Fin N → Fin m → ℝ) (i : Fin N) (r : Fin m) :
    packXUS x u s (Sum.inr (Sum.inr (i, r))) = s i r := rfl

/-- Extract `(x_i, u)` from a slacked coordinate vector `w : BlockSlackVar N nx nu m → ℝ`. -/
def unpackSlackX {N nx nu m : ℕ} (w : BlockSlackVar N nx nu m → ℝ) (i : Fin N) : Fin nx → ℝ :=
  fun j ↦ w (Sum.inl (i, j))

/-- Extract `u` from a slacked coordinate vector `w : BlockSlackVar N nx nu m → ℝ`. -/
def unpackSlackU {N nx nu m : ℕ} (w : BlockSlackVar N nx nu m → ℝ) : Fin nu → ℝ :=
  fun k ↦ w (Sum.inr (Sum.inl k))

/-- Extract `s_i` from a slacked coordinate vector `w : BlockSlackVar N nx nu m → ℝ`. -/
def unpackSlackS {N nx nu m : ℕ} (w : BlockSlackVar N nx nu m → ℝ) (i : Fin N) : Fin m → ℝ :=
  fun r ↦ w (Sum.inr (Sum.inr (i, r)))

@[simp, grind =] lemma unpackSlackX_apply {N nx nu m : ℕ} (w : BlockSlackVar N nx nu m → ℝ)
    (i : Fin N) (j : Fin nx) : unpackSlackX w i j = w (Sum.inl (i, j)) := rfl

@[simp, grind =] lemma unpackSlackU_apply {N nx nu m : ℕ} (w : BlockSlackVar N nx nu m → ℝ)
    (k : Fin nu) : unpackSlackU w k = w (Sum.inr (Sum.inl k)) := rfl

@[simp, grind =] lemma unpackSlackS_apply {N nx nu m : ℕ} (w : BlockSlackVar N nx nu m → ℝ)
    (i : Fin N) (r : Fin m) : unpackSlackS w i r = w (Sum.inr (Sum.inr (i, r))) := rfl

@[simp] lemma packXUS_unpack {N nx nu m : ℕ} (w : BlockSlackVar N nx nu m → ℝ) :
    packXUS (unpackSlackX w) (unpackSlackU w) (unpackSlackS w) = w := by
  ext (⟨i, j⟩ | (k | ⟨i, r⟩)) <;> rfl

/-- Linear projection `(x, u) ↦ x_i` as a continuous linear map from
`EuclideanSpace ℝ (BlockFullVar N nx nu)` to `(Fin nx → ℝ)`. -/
noncomputable def projXCLM (N nx nu : ℕ) (i : Fin N) :
    EuclideanSpace ℝ (BlockFullVar N nx nu) →L[ℝ] (Fin nx → ℝ) where
  toFun v j := v (Sum.inl (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (i, j))).continuous

/-- Linear projection `(x, u) ↦ u` as a continuous linear map from
`EuclideanSpace ℝ (BlockFullVar N nx nu)` to `(Fin nu → ℝ)`. -/
noncomputable def projUCLM (N nx nu : ℕ) :
    EuclideanSpace ℝ (BlockFullVar N nx nu) →L[ℝ] (Fin nu → ℝ) where
  toFun v k := v (Sum.inr k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr k)).continuous

/-- Linear pairing `(x, u) ↦ (x_i, u)` as a continuous linear map from
`EuclideanSpace ℝ (BlockFullVar N nx nu)`. -/
noncomputable def pairXUCLM (N nx nu : ℕ) (i : Fin N) :
    EuclideanSpace ℝ (BlockFullVar N nx nu) →L[ℝ] ((Fin nx → ℝ) × (Fin nu → ℝ)) :=
  (projXCLM N nx nu i).prod (projUCLM N nx nu)

/-- Linear projection `(x, u, s) ↦ (x_i, u)` on the slacked Euclidean space. -/
noncomputable def pairSlackXUCLM (N nx nu m : ℕ) (i : Fin N) :
    EuclideanSpace ℝ (BlockSlackVar N nx nu m) →L[ℝ] ((Fin nx → ℝ) × (Fin nu → ℝ)) where
  toFun v := (fun j ↦ v (Sum.inl (i, j)), fun k ↦ v (Sum.inr (Sum.inl k)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_pi fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (i, j))).continuous).prodMk
    (continuous_pi fun k ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inl k))).continuous)

/-- Coordinate evaluation of a standard basis vector in `EuclideanSpace ℝ ι`. -/
lemma euclideanSpace_single_apply {ι : Type*} [DecidableEq ι] (a b : ι) (c : ℝ) :
    (EuclideanSpace.single a c : EuclideanSpace ℝ ι) b = if b = a then c else 0 := by
  change (PiLp.single 2 a c : PiLp 2 (fun _ : ι ↦ ℝ)).ofLp b = if b = a then c else 0
  rw [PiLp.single_apply]

lemma pairXUCLM_apply_packXU {N nx nu : ℕ} (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ)
    (i : Fin N) :
    pairXUCLM N nx nu i (WithLp.toLp 2 (packXU x u)) = (x i, u) := rfl

lemma pairSlackXUCLM_apply_packXUS {N nx nu m : ℕ} (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ)
    (s : Fin N → Fin m → ℝ) (i : Fin N) :
    pairSlackXUCLM N nx nu m i (WithLp.toLp 2 (packXUS x u s)) = (x i, u) := rfl

lemma pairXUCLM_single_inl {N nx nu : ℕ} (i i' : Fin N) (j : Fin nx) :
    pairXUCLM N nx nu i' (EuclideanSpace.single (Sum.inl (i, j)) (1 : ℝ)) =
      if i' = i then (Pi.single j (1 : ℝ), 0) else (0, 0) := by
  by_cases hi : i' = i
  · subst hi
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    refine Prod.ext (funext fun j' ↦ ?_) (funext fun k' ↦ ?_)
    · have h1 : (EuclideanSpace.single (Sum.inl (i', j)) (1 : ℝ) :
          EuclideanSpace ℝ (BlockFullVar N nx nu)) (Sum.inl (i', j')) =
            if j' = j then 1 else 0 := by
        rw [euclideanSpace_single_apply]; simp
      have h2 : (Pi.single j (1 : ℝ) : Fin nx → ℝ) j' = if j' = j then 1 else 0 := by
        rw [Pi.single_apply]
      exact h1.trans h2.symm
    · have h1 : (EuclideanSpace.single (Sum.inl (i', j)) (1 : ℝ) :
          EuclideanSpace ℝ (BlockFullVar N nx nu)) (Sum.inr k') = 0 := by
        rw [euclideanSpace_single_apply]; simp
      exact h1
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    refine Prod.ext (funext fun j' ↦ ?_) (funext fun k' ↦ ?_)
    · have h1 : (EuclideanSpace.single (Sum.inl (i, j)) (1 : ℝ) :
          EuclideanSpace ℝ (BlockFullVar N nx nu)) (Sum.inl (i', j')) = 0 := by
        rw [euclideanSpace_single_apply]; simp [hi]
      exact h1
    · have h1 : (EuclideanSpace.single (Sum.inl (i, j)) (1 : ℝ) :
          EuclideanSpace ℝ (BlockFullVar N nx nu)) (Sum.inr k') = 0 := by
        rw [euclideanSpace_single_apply]; simp
      exact h1

lemma pairXUCLM_single_inr {N nx nu : ℕ} (i : Fin N) (k : Fin nu) :
    pairXUCLM N nx nu i (EuclideanSpace.single (Sum.inr k) (1 : ℝ)) =
      (0, Pi.single k (1 : ℝ)) := by
  refine Prod.ext (funext fun j' ↦ ?_) (funext fun k' ↦ ?_)
  · have h1 : (EuclideanSpace.single (Sum.inr k) (1 : ℝ) :
        EuclideanSpace ℝ (BlockFullVar N nx nu)) (Sum.inl (i, j')) = 0 := by
      rw [euclideanSpace_single_apply]; simp
    exact h1
  · have h1 : (EuclideanSpace.single (Sum.inr k) (1 : ℝ) :
        EuclideanSpace ℝ (BlockFullVar N nx nu)) (Sum.inr k') =
          if k' = k then 1 else 0 := by
      rw [euclideanSpace_single_apply]; simp
    have h2 : (Pi.single k (1 : ℝ) : Fin nu → ℝ) k' = if k' = k then 1 else 0 := by
      rw [Pi.single_apply]
    exact h1.trans h2.symm

lemma pairSlackXUCLM_single_inl {N nx nu m : ℕ} (i i' : Fin N) (j : Fin nx) :
    pairSlackXUCLM N nx nu m i' (EuclideanSpace.single (Sum.inl (i, j)) (1 : ℝ)) =
      if i' = i then (Pi.single j (1 : ℝ), 0) else (0, 0) := by
  by_cases hi : i' = i
  · subst hi
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    refine Prod.ext (funext fun j' ↦ ?_) (funext fun k' ↦ ?_)
    · have h1 : (EuclideanSpace.single (Sum.inl (i', j)) (1 : ℝ) :
          EuclideanSpace ℝ (BlockSlackVar N nx nu m)) (Sum.inl (i', j')) =
            if j' = j then 1 else 0 := by
        rw [euclideanSpace_single_apply]; simp
      have h2 : (Pi.single j (1 : ℝ) : Fin nx → ℝ) j' = if j' = j then 1 else 0 := by
        rw [Pi.single_apply]
      exact h1.trans h2.symm
    · have h1 : (EuclideanSpace.single (Sum.inl (i', j)) (1 : ℝ) :
          EuclideanSpace ℝ (BlockSlackVar N nx nu m)) (Sum.inr (Sum.inl k')) = 0 := by
        rw [euclideanSpace_single_apply]; simp
      exact h1
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    refine Prod.ext (funext fun j' ↦ ?_) (funext fun k' ↦ ?_)
    · have h1 : (EuclideanSpace.single (Sum.inl (i, j)) (1 : ℝ) :
          EuclideanSpace ℝ (BlockSlackVar N nx nu m)) (Sum.inl (i', j')) = 0 := by
        rw [euclideanSpace_single_apply]; simp [hi]
      exact h1
    · have h1 : (EuclideanSpace.single (Sum.inl (i, j)) (1 : ℝ) :
          EuclideanSpace ℝ (BlockSlackVar N nx nu m)) (Sum.inr (Sum.inl k')) = 0 := by
        rw [euclideanSpace_single_apply]; simp
      exact h1

lemma pairSlackXUCLM_single_inr_inl {N nx nu m : ℕ} (i : Fin N) (k : Fin nu) :
    pairSlackXUCLM N nx nu m i (EuclideanSpace.single (Sum.inr (Sum.inl k)) (1 : ℝ)) =
      (0, Pi.single k (1 : ℝ)) := by
  refine Prod.ext (funext fun j' ↦ ?_) (funext fun k' ↦ ?_)
  · have h1 : (EuclideanSpace.single (Sum.inr (Sum.inl k)) (1 : ℝ) :
        EuclideanSpace ℝ (BlockSlackVar N nx nu m)) (Sum.inl (i, j')) = 0 := by
      rw [euclideanSpace_single_apply]; simp
    exact h1
  · have h1 : (EuclideanSpace.single (Sum.inr (Sum.inl k)) (1 : ℝ) :
        EuclideanSpace ℝ (BlockSlackVar N nx nu m)) (Sum.inr (Sum.inl k')) =
          if k' = k then 1 else 0 := by
      rw [euclideanSpace_single_apply]; simp
    have h2 : (Pi.single k (1 : ℝ) : Fin nu → ℝ) k' = if k' = k then 1 else 0 := by
      rw [Pi.single_apply]
    exact h1.trans h2.symm

lemma pairSlackXUCLM_single_inr_inr {N nx nu m : ℕ} (i i' : Fin N) (r : Fin m) :
    pairSlackXUCLM N nx nu m i' (EuclideanSpace.single (Sum.inr (Sum.inr (i, r))) (1 : ℝ)) =
      0 := by
  refine Prod.ext (funext fun j' ↦ ?_) (funext fun k' ↦ ?_)
  · have h1 : (EuclideanSpace.single (Sum.inr (Sum.inr (i, r))) (1 : ℝ) :
        EuclideanSpace ℝ (BlockSlackVar N nx nu m)) (Sum.inl (i', j')) = 0 := by
      rw [euclideanSpace_single_apply]; simp
    exact h1
  · have h1 : (EuclideanSpace.single (Sum.inr (Sum.inr (i, r))) (1 : ℝ) :
        EuclideanSpace ℝ (BlockSlackVar N nx nu m)) (Sum.inr (Sum.inl k')) = 0 := by
      rw [euclideanSpace_single_apply]; simp
    exact h1

end IndexHelpers

/-- Block-structured two-stage nonlinear program `\eqref{eq:originalproblem}` with `N` scenario
blocks, state dimension `nx`, control dimension `nu`, and per-block inequality dimension `m`,
carrying `C^2` regularity of `f_i`, `g_i`, and `h_i`. -/
@[ext]
structure BlockNLP (N nx nu m : ℕ) where
  /-- Scenario objective functions `f_i(x_i, u)`. -/
  obj : Fin N → (Fin nx → ℝ) × (Fin nu → ℝ) → ℝ
  /-- Scenario state equality functions `g_i(x_i, u) = 0`. -/
  eqCon : Fin N → (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)
  /-- Scenario inequality functions `h_i(x_i, u) ≤ 0`. -/
  ineqCon : Fin N → (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin m → ℝ)
  /-- Twice continuous differentiability of each `f_i`. -/
  contDiff_obj : ∀ i, ContDiff ℝ 2 (obj i)
  /-- Twice continuous differentiability of each `g_i`. -/
  contDiff_eqCon : ∀ i, ContDiff ℝ 2 (eqCon i)
  /-- Twice continuous differentiability of each `h_i`. -/
  contDiff_ineqCon : ∀ i, ContDiff ℝ 2 (ineqCon i)

namespace BlockNLP

section Formulations

variable {N nx nu m : ℕ} (P : BlockNLP N nx nu m)

/-- Extended objective `f(x, u) = ∑ i, f_i(x_i, u)`. -/
def extObj (w : EuclideanSpace ℝ (BlockFullVar N nx nu)) : ℝ :=
  ∑ i : Fin N, P.obj i (unpackX w.ofLp i, unpackU w.ofLp)

/-- Extended equality map `g(x, u) = (g_1(x_1, u), …, g_N(x_N, u))`. -/
def extEq (w : EuclideanSpace ℝ (BlockFullVar N nx nu)) (p : Fin N × Fin nx) : ℝ :=
  P.eqCon p.1 (unpackX w.ofLp p.1, unpackU w.ofLp) p.2

/-- Extended inequality map `h(x, u) = (h_1(x_1, u), …, h_N(x_N, u))`. -/
def extIneq (w : EuclideanSpace ℝ (BlockFullVar N nx nu)) (p : Fin N × Fin m) : ℝ :=
  P.ineqCon p.1 (unpackX w.ofLp p.1, unpackU w.ofLp) p.2

/-- Original block-structured nonlinear program `\eqref{eq:originalproblem}` wrapped as an
`Optimization.NonlinearProgram` over `EuclideanSpace ℝ (BlockFullVar N nx nu)`. Note that
`Optimization.NonlinearProgram.ineqCon` encodes `0 ≤ ineqCon`, so the paper's `h_i ≤ 0` becomes
`-h_i ≥ 0` alongside bound inequalities `x_i ≥ 0` and `u ≥ 0`. -/
noncomputable def originalProgram :
    NonlinearProgram (EuclideanSpace ℝ (BlockFullVar N nx nu)) (Fin N × Fin nx)
      (BlockFullVar N nx nu ⊕ (Fin N × Fin m)) where
  obj := P.extObj
  eqCon p w := P.extEq w p
  ineqCon := Sum.elim (fun b w ↦ w.ofLp b) (fun p w ↦ -P.extIneq w p)

/-- Replicated-control feasible predicate with local controls `u_loc i` satisfying `u_loc i = u`,
corresponding to the separable primal decomposition reformulation (lines 247–250). -/
def IsReplicatedFeasible (x : Fin N → Fin nx → ℝ) (u_loc : Fin N → Fin nu → ℝ)
    (u : Fin nu → ℝ) : Prop :=
  (∀ i, u_loc i = u) ∧
  (∀ i j, 0 ≤ x i j) ∧ (∀ k, 0 ≤ u k) ∧
  (∀ i j, P.eqCon i (x i, u_loc i) j = 0) ∧
  (∀ i r, P.ineqCon i (x i, u_loc i) r ≤ 0)

/-- Equivalence between feasibility of the replicated-control formulation and
`P.originalProgram`. -/
theorem replicated_feasible_iff_original (x : Fin N → Fin nx → ℝ) (u_loc : Fin N → Fin nu → ℝ)
    (u : Fin nu → ℝ) :
    P.IsReplicatedFeasible x u_loc u ↔
      (∀ i, u_loc i = u) ∧
        P.originalProgram.IsFeasible (WithLp.toLp 2 (packXU x u)) := by
  rw [NonlinearProgram.isFeasible_iff]
  constructor
  · rintro ⟨hu, hx, hu0, hg, hh⟩
    refine ⟨hu, ⟨fun ⟨i, j⟩ ↦ ?_, ?_⟩⟩
    · simpa [originalProgram, extEq, hu i] using hg i j
    · rintro ((⟨i, j⟩ | k) | ⟨i, r⟩)
      · exact hx i j
      · exact hu0 k
      · change 0 ≤ -P.extIneq (WithLp.toLp 2 (packXU x u)) (i, r)
        simpa [extIneq, hu i] using neg_nonneg.mpr (hh i r)
  · rintro ⟨hu, hg, hineq⟩
    refine ⟨hu, fun i j ↦ hineq (Sum.inl (Sum.inl (i, j))),
      fun k ↦ hineq (Sum.inl (Sum.inr k)), fun i j ↦ ?_, fun i r ↦ ?_⟩
    · simpa [hu i, originalProgram, extEq] using hg (i, j)
    · have := hineq (Sum.inr (i, r))
      simpa [hu i, originalProgram, extIneq] using this

/-- Slack-augmented standard-form program `\eqref{eq:slackedproblem}` on
`EuclideanSpace ℝ (BlockSlackVar N nx nu m)`:
minimize `∑ i, f_i(x_i, u)` subject to `g_i(x_i, u) = 0`, `h_i(x_i, u) + s_i = 0`, and
`x_i ≥ 0`, `u ≥ 0`, `s_i ≥ 0`. -/
noncomputable def slackedProgram :
    NonlinearProgram (EuclideanSpace ℝ (BlockSlackVar N nx nu m))
      ((Fin N × Fin nx) ⊕ (Fin N × Fin m)) (BlockSlackVar N nx nu m) where
  obj w := ∑ i : Fin N, P.obj i (unpackSlackX w.ofLp i, unpackSlackU w.ofLp)
  eqCon := Sum.elim
    (fun p w ↦ P.eqCon p.1 (unpackSlackX w.ofLp p.1, unpackSlackU w.ofLp) p.2)
    (fun p w ↦ P.ineqCon p.1 (unpackSlackX w.ofLp p.1, unpackSlackU w.ofLp) p.2 +
      unpackSlackS w.ofLp p.1 p.2)
  ineqCon b w := w.ofLp b

/-- Feasibility of `(x, u)` in `originalProgram` holds iff there exist nonnegative slacks
`s ≥ 0` making `(x, u, s)` feasible in `slackedProgram`. -/
theorem slacked_feasible_iff_original (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ) :
    P.originalProgram.IsFeasible (WithLp.toLp 2 (packXU x u)) ↔
      ∃ s : Fin N → Fin m → ℝ,
        P.slackedProgram.IsFeasible (WithLp.toLp 2 (packXUS x u s)) := by
  rw [NonlinearProgram.isFeasible_iff]
  constructor
  · rintro ⟨hg, hineq⟩
    refine ⟨fun i r ↦ -P.ineqCon i (x i, u) r, (P.slackedProgram.isFeasible_iff _).mpr ⟨?_, ?_⟩⟩
    · rintro (⟨i, j⟩ | ⟨i, r⟩)
      · exact hg (i, j)
      · change P.ineqCon i (unpackSlackX (packXUS x u (fun i r ↦ -P.ineqCon i (x i, u) r)) i,
            unpackSlackU (packXUS x u (fun i r ↦ -P.ineqCon i (x i, u) r))) r +
          unpackSlackS (packXUS x u (fun i r ↦ -P.ineqCon i (x i, u) r)) i r = 0
        have hx : unpackSlackX (packXUS x u (fun i r ↦ -P.ineqCon i (x i, u) r)) i = x i := rfl
        have hu : unpackSlackU (packXUS x u (fun i r ↦ -P.ineqCon i (x i, u) r)) = u := rfl
        have hs : unpackSlackS (packXUS x u (fun i r ↦ -P.ineqCon i (x i, u) r)) i r =
            -P.ineqCon i (x i, u) r := rfl
        rw [hx, hu, hs, add_neg_cancel]
    · rintro (⟨i, j⟩ | (k | ⟨i, r⟩))
      · exact hineq (Sum.inl (Sum.inl (i, j)))
      · exact hineq (Sum.inl (Sum.inr k))
      · exact hineq (Sum.inr (i, r))
  · rintro ⟨s, hs⟩
    rw [NonlinearProgram.isFeasible_iff] at hs
    refine ⟨fun ⟨i, j⟩ ↦ hs.1 (Sum.inl (i, j)), ?_⟩
    rintro ((⟨i, j⟩ | k) | ⟨i, r⟩)
    · exact hs.2 (Sum.inl (i, j))
    · exact hs.2 (Sum.inr (Sum.inl k))
    · have hs_eq : P.ineqCon i (x i, u) r + s i r = 0 := hs.1 (Sum.inr (i, r))
      have hs_nn : 0 ≤ s i r := hs.2 (Sum.inr (Sum.inr (i, r)))
      change 0 ≤ -P.extIneq (WithLp.toLp 2 (packXU x u)) (i, r)
      have hx : unpackX (WithLp.toLp 2 (packXU x u)).ofLp i = x i := rfl
      have hu : unpackU (WithLp.toLp 2 (packXU x u)).ofLp = u := rfl
      simp only [extIneq, hx, hu]
      linarith

/-- Global minimization of `P.originalProgram` at `(x, u)` is equivalent to global minimization
of `P.slackedProgram` at `(x, u, -h(x, u))` when `(x, u)` is feasible. -/
theorem slacked_isMinOn_iff_original {x : Fin N → Fin nx → ℝ} {u : Fin nu → ℝ} :
    IsMinOn P.originalProgram.obj P.originalProgram.feasibleSet (WithLp.toLp 2 (packXU x u)) ↔
      IsMinOn P.slackedProgram.obj P.slackedProgram.feasibleSet
        (WithLp.toLp 2 (packXUS x u (fun i r ↦ -P.ineqCon i (x i, u) r))) := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal,
    NonlinearProgram.mem_feasibleSet_iff]
  constructor
  · intro hmin w hw
    let x' := unpackSlackX w.ofLp
    let u' := unpackSlackU w.ofLp
    let s' := unpackSlackS w.ofLp
    have hw_s : P.slackedProgram.IsFeasible (WithLp.toLp 2 (packXUS x' u' s')) := by
      have hp : WithLp.toLp 2 (packXUS x' u' s') = w := by
        apply (WithLp.equiv 2 (BlockSlackVar N nx nu m → ℝ)).injective
        exact packXUS_unpack w.ofLp
      rw [hp]; exact hw
    have hw_orig : P.originalProgram.IsFeasible (WithLp.toLp 2 (packXU x' u')) :=
      (P.slacked_feasible_iff_original x' u').mpr ⟨s', hw_s⟩
    have hle : P.originalProgram.obj (WithLp.toLp 2 (packXU x u)) ≤
        P.originalProgram.obj (WithLp.toLp 2 (packXU x' u')) :=
      hmin (WithLp.toLp 2 (packXU x' u')) hw_orig
    have h1 : P.originalProgram.obj (WithLp.toLp 2 (packXU x u)) = ∑ i, P.obj i (x i, u) := rfl
    have h2 : P.originalProgram.obj (WithLp.toLp 2 (packXU x' u')) =
        ∑ i, P.obj i (unpackSlackX w.ofLp i, unpackSlackU w.ofLp) := rfl
    have h3 : P.slackedProgram.obj
        (WithLp.toLp 2 (packXUS x u (fun i r ↦ -P.ineqCon i (x i, u) r))) =
        ∑ i, P.obj i (x i, u) := rfl
    have h4 : P.slackedProgram.obj w =
        ∑ i, P.obj i (unpackSlackX w.ofLp i, unpackSlackU w.ofLp) := rfl
    linarith
  · intro hmin w hw
    let x' := unpackX w.ofLp
    let u' := unpackU w.ofLp
    have hw_u : P.originalProgram.IsFeasible (WithLp.toLp 2 (packXU x' u')) := by
      have hp : WithLp.toLp 2 (packXU x' u') = w := by
        apply (WithLp.equiv 2 (BlockFullVar N nx nu → ℝ)).injective
        exact packXU_unpack w.ofLp
      rw [hp]; exact hw
    obtain ⟨s', hs'⟩ := (P.slacked_feasible_iff_original x' u').mp hw_u
    have hle : P.slackedProgram.obj
        (WithLp.toLp 2 (packXUS x u (fun i r ↦ -P.ineqCon i (x i, u) r))) ≤
        P.slackedProgram.obj (WithLp.toLp 2 (packXUS x' u' s')) :=
      hmin (WithLp.toLp 2 (packXUS x' u' s')) hs'
    have h1 : P.slackedProgram.obj
        (WithLp.toLp 2 (packXUS x u (fun i r ↦ -P.ineqCon i (x i, u) r))) =
        ∑ i, P.obj i (x i, u) := rfl
    have h2 : P.slackedProgram.obj (WithLp.toLp 2 (packXUS x' u' s')) =
        ∑ i, P.obj i (x' i, u') := rfl
    have h3 : P.originalProgram.obj (WithLp.toLp 2 (packXU x u)) = ∑ i, P.obj i (x i, u) := rfl
    have h4 : P.originalProgram.obj w = ∑ i, P.obj i (x' i, u') := rfl
    linarith

/-! ### 2. Extended Lagrangian, Smoothness, Jacobians, and Block-Angular Hessian -/

/-- Extended Lagrangian `\eqref{eq:lagrangian}` associated to `\eqref{eq:slackedproblem}`:
`L(x, u, s; y, z, lam, kappa, nu)` equal to
`∑ i, (f_i + y_iᵀ g_i + z_iᵀ (h_i + s_i) - κ_iᵀ x_i - ν_iᵀ s_i) - λᵀ u`. -/
def lagrangian (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ) (s : Fin N → Fin m → ℝ)
    (y : Fin N → Fin nx → ℝ) (z : Fin N → Fin m → ℝ)
    (lam : Fin nu → ℝ) (kappa : Fin N → Fin nx → ℝ) (nu_mul : Fin N → Fin m → ℝ) : ℝ :=
  (∑ i : Fin N, (P.obj i (x i, u) +
    (∑ j : Fin nx, y i j * P.eqCon i (x i, u) j) +
    (∑ r : Fin m, z i r * (P.ineqCon i (x i, u) r + s i r)) -
    (∑ j : Fin nx, kappa i j * x i j) -
    (∑ r : Fin m, nu_mul i r * s i r))) -
    ∑ k : Fin nu, lam k * u k

theorem lagrangian_def (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ) (s : Fin N → Fin m → ℝ)
    (y : Fin N → Fin nx → ℝ) (z : Fin N → Fin m → ℝ)
    (lam : Fin nu → ℝ) (kappa : Fin N → Fin nx → ℝ) (nu_mul : Fin N → Fin m → ℝ) :
    P.lagrangian x u s y z lam kappa nu_mul =
      (∑ i : Fin N, (P.obj i (x i, u) +
        (∑ j : Fin nx, y i j * P.eqCon i (x i, u) j) +
        (∑ r : Fin m, z i r * (P.ineqCon i (x i, u) r + s i r)) -
        (∑ j : Fin nx, kappa i j * x i j) -
        (∑ r : Fin m, nu_mul i r * s i r))) -
        ∑ k : Fin nu, lam k * u k := rfl

/-- Matching `P.lagrangian` with `P.slackedProgram.lagrangian` (which uses `-` in front of the
equality multipliers, so `μ_eq = Sum.elim (-y) (-z)`). -/
theorem lagrangian_eq_nonlinearProgram (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ)
    (s : Fin N → Fin m → ℝ) (y : Fin N → Fin nx → ℝ) (z : Fin N → Fin m → ℝ)
    (lam : Fin nu → ℝ) (kappa : Fin N → Fin nx → ℝ) (nu_mul : Fin N → Fin m → ℝ) :
    P.lagrangian x u s y z lam kappa nu_mul =
      P.slackedProgram.lagrangian (WithLp.toLp 2 (packXUS x u s))
        (Sum.elim (fun p ↦ -y p.1 p.2) (fun p ↦ -z p.1 p.2))
        (Sum.elim (Function.uncurry kappa) (Sum.elim lam (Function.uncurry nu_mul))) := by
  have hx : ∀ i, unpackSlackX (WithLp.toLp 2 (packXUS x u s)).ofLp i = x i := fun _ ↦ rfl
  have hu : unpackSlackU (WithLp.toLp 2 (packXUS x u s)).ofLp = u := rfl
  simp only [lagrangian_def, NonlinearProgram.lagrangian_apply, slackedProgram,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
    Function.uncurry_apply_pair, packXUS_inl, packXUS_inr_inl, packXUS_inr_inr,
    unpackSlackS_apply, hx, hu, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- Equality-constraint Jacobian matrix `G = ∂_{(x, u)} g(x, u)` of size
`(Fin N × Fin nx) × BlockFullVar N nx nu`. -/
noncomputable def eqJacobian (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ) :
    Matrix (Fin N × Fin nx) (BlockFullVar N nx nu) ℝ :=
  Matrix.of fun p b ↦
    fderiv ℝ (fun w ↦ P.extEq w p) (WithLp.toLp 2 (packXU x u)) (EuclideanSpace.single b (1 : ℝ))

/-- Inequality-constraint Jacobian matrix `H = ∂_{(x, u)} h(x, u)` of size
`(Fin N × Fin m) × BlockFullVar N nx nu`. -/
noncomputable def ineqJacobian (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ) :
    Matrix (Fin N × Fin m) (BlockFullVar N nx nu) ℝ :=
  Matrix.of fun p b ↦
    fderiv ℝ (fun w ↦ P.extIneq w p) (WithLp.toLp 2 (packXU x u)) (EuclideanSpace.single b (1 : ℝ))

/-- Block state Jacobian `G_x^i` for scenario `i`. -/
noncomputable def blockEqJacX (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  Matrix.of fun j₁ j₂ ↦ fderiv ℝ (P.eqCon i) (x_i, u) (Pi.single j₂ (1 : ℝ), 0) j₁

@[simp, grind =] theorem blockEqJacX_apply (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ)
    (j₁ j₂ : Fin nx) :
    P.blockEqJacX i x_i u j₁ j₂ = fderiv ℝ (P.eqCon i) (x_i, u) (Pi.single j₂ (1 : ℝ), 0) j₁ :=
  rfl

/-- Block control Jacobian `G_u^i` for scenario `i`. -/
noncomputable def blockEqJacU (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) :
    Matrix (Fin nx) (Fin nu) ℝ :=
  Matrix.of fun j k ↦ fderiv ℝ (P.eqCon i) (x_i, u) (0, Pi.single k (1 : ℝ)) j

@[simp, grind =] theorem blockEqJacU_apply (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ)
    (j : Fin nx) (k : Fin nu) :
    P.blockEqJacU i x_i u j k = fderiv ℝ (P.eqCon i) (x_i, u) (0, Pi.single k (1 : ℝ)) j :=
  rfl

/-- Block inequality state Jacobian `H_x^i` for scenario `i`. -/
noncomputable def blockIneqJacX (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) :
    Matrix (Fin m) (Fin nx) ℝ :=
  Matrix.of fun r j ↦ fderiv ℝ (P.ineqCon i) (x_i, u) (Pi.single j (1 : ℝ), 0) r

@[simp, grind =] theorem blockIneqJacX_apply (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ)
    (r : Fin m) (j : Fin nx) :
    P.blockIneqJacX i x_i u r j = fderiv ℝ (P.ineqCon i) (x_i, u) (Pi.single j (1 : ℝ), 0) r :=
  rfl

/-- Block inequality control Jacobian `H_u^i` for scenario `i`. -/
noncomputable def blockIneqJacU (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) :
    Matrix (Fin m) (Fin nu) ℝ :=
  Matrix.of fun r k ↦ fderiv ℝ (P.ineqCon i) (x_i, u) (0, Pi.single k (1 : ℝ)) r

@[simp, grind =] theorem blockIneqJacU_apply (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ)
    (r : Fin m) (k : Fin nu) :
    P.blockIneqJacU i x_i u r k = fderiv ℝ (P.ineqCon i) (x_i, u) (0, Pi.single k (1 : ℝ)) r :=
  rfl

private lemma fderiv_extEq_eq (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ) (p : Fin N × Fin nx)
    (v : EuclideanSpace ℝ (BlockFullVar N nx nu)) :
    fderiv ℝ (fun w ↦ P.extEq w p) (WithLp.toLp 2 (packXU x u)) v =
      fderiv ℝ (P.eqCon p.1) (x p.1, u) (pairXUCLM N nx nu p.1 v) p.2 := by
  let proj_p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin nx ↦ ℝ) p.2
  have hg := (((P.contDiff_eqCon p.1).differentiable (by norm_num) _).hasFDerivAt).comp
    (WithLp.toLp 2 (packXU x u)) (pairXUCLM N nx nu p.1).hasFDerivAt
  have hp := (proj_p.hasFDerivAt).comp (WithLp.toLp 2 (packXU x u)) hg
  have heq : ⇑proj_p ∘ P.eqCon p.1 ∘ ⇑(pairXUCLM N nx nu p.1) = fun w ↦ P.extEq w p := rfl
  rw [← heq, hp.fderiv]
  rfl

private lemma fderiv_extIneq_eq (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ) (p : Fin N × Fin m)
    (v : EuclideanSpace ℝ (BlockFullVar N nx nu)) :
    fderiv ℝ (fun w ↦ P.extIneq w p) (WithLp.toLp 2 (packXU x u)) v =
      fderiv ℝ (P.ineqCon p.1) (x p.1, u) (pairXUCLM N nx nu p.1 v) p.2 := by
  let proj_p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) p.2
  have hh := (((P.contDiff_ineqCon p.1).differentiable (by norm_num) _).hasFDerivAt).comp
    (WithLp.toLp 2 (packXU x u)) (pairXUCLM N nx nu p.1).hasFDerivAt
  have hp := (proj_p.hasFDerivAt).comp (WithLp.toLp 2 (packXU x u)) hh
  have heq : ⇑proj_p ∘ P.ineqCon p.1 ∘ ⇑(pairXUCLM N nx nu p.1) = fun w ↦ P.extIneq w p := rfl
  rw [← heq, hp.fderiv]
  rfl

/-- Block-angular decomposition of `G = P.eqJacobian x u`: diagonal blocks `G_x^i`, zero
off-diagonal state blocks `i ≠ i'`, and right border `G_u^i`. -/
theorem eqJacobian_block (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ) (i : Fin N) (j₁ : Fin nx) :
    (∀ i' j₂, P.eqJacobian x u (i, j₁) (Sum.inl (i', j₂)) =
      if i' = i then P.blockEqJacX i (x i) u j₁ j₂ else 0) ∧
    (∀ k, P.eqJacobian x u (i, j₁) (Sum.inr k) = P.blockEqJacU i (x i) u j₁ k) := by
  refine ⟨fun i' j₂ ↦ ?_, fun k ↦ ?_⟩
  · simp only [eqJacobian, Matrix.of_apply, fderiv_extEq_eq, pairXUCLM_single_inl]
    by_cases hi : i' = i
    · subst hi; simp [blockEqJacX]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi]
      change (fderiv ℝ (P.eqCon i) (x i, u)) 0 j₁ = 0
      simp
  · simp only [eqJacobian, Matrix.of_apply, fderiv_extEq_eq, pairXUCLM_single_inr]
    rfl

/-- Block-angular decomposition of `H = P.ineqJacobian x u`. -/
theorem ineqJacobian_block (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ) (i : Fin N) (r : Fin m) :
    (∀ i' j, P.ineqJacobian x u (i, r) (Sum.inl (i', j)) =
      if i' = i then P.blockIneqJacX i (x i) u r j else 0) ∧
    (∀ k, P.ineqJacobian x u (i, r) (Sum.inr k) = P.blockIneqJacU i (x i) u r k) := by
  refine ⟨fun i' j ↦ ?_, fun k ↦ ?_⟩
  · simp only [ineqJacobian, Matrix.of_apply, fderiv_extIneq_eq, pairXUCLM_single_inl]
    by_cases hi : i' = i
    · subst hi; simp [blockIneqJacX]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi]
      change (fderiv ℝ (P.ineqCon i) (x i, u)) 0 r = 0
      simp
  · simp only [ineqJacobian, Matrix.of_apply, fderiv_extIneq_eq, pairXUCLM_single_inr]
    rfl

/-- Reduced Lagrangian in `(x, u)` variables (with equality multipliers `(y, z)`, omitting the
linear terms `-κᵀ x - νᵀ s - λᵀ u` whose second derivatives vanish):
`L_xu(x, u; y, z) = ∑ i, (f_i(x_i, u) + y_iᵀ g_i(x_i, u) + z_iᵀ h_i(x_i, u))`. -/
def reducedLagXU (y : Fin N → Fin nx → ℝ) (z : Fin N → Fin m → ℝ)
    (w : EuclideanSpace ℝ (BlockFullVar N nx nu)) : ℝ :=
  ∑ i : Fin N, (P.obj i (unpackX w.ofLp i, unpackU w.ofLp) +
    (∑ j : Fin nx, y i j * P.eqCon i (unpackX w.ofLp i, unpackU w.ofLp) j) +
    (∑ r : Fin m, z i r * P.ineqCon i (unpackX w.ofLp i, unpackU w.ofLp) r))

/-- Per-scenario Lagrangian `L_i(x_i, u; y_i, z_i) = f_i + y_iᵀ g_i + z_iᵀ h_i`. -/
def blockLag (i : Fin N) (y_i : Fin nx → ℝ) (z_i : Fin m → ℝ)
    (xu : (Fin nx → ℝ) × (Fin nu → ℝ)) : ℝ :=
  P.obj i xu + (∑ j : Fin nx, y_i j * P.eqCon i xu j) +
    (∑ r : Fin m, z_i r * P.ineqCon i xu r)

theorem blockLag_def (i : Fin N) (y_i : Fin nx → ℝ) (z_i : Fin m → ℝ)
    (xu : (Fin nx → ℝ) × (Fin nu → ℝ)) :
    P.blockLag i y_i z_i xu = P.obj i xu + (∑ j : Fin nx, y_i j * P.eqCon i xu j) +
      (∑ r : Fin m, z_i r * P.ineqCon i xu r) := rfl

private lemma contDiff_blockLag (i : Fin N) (y_i : Fin nx → ℝ) (z_i : Fin m → ℝ) :
    ContDiff ℝ 2 (P.blockLag i y_i z_i) :=
  ((P.contDiff_obj i).add (ContDiff.sum fun j _ ↦ contDiff_const.mul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin nx ↦ ℝ) j).contDiff.comp
      (P.contDiff_eqCon i)))).add (ContDiff.sum fun r _ ↦ contDiff_const.mul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) r).contDiff.comp
      (P.contDiff_ineqCon i)))

private lemma contDiff_reducedLagXU (y : Fin N → Fin nx → ℝ) (z : Fin N → Fin m → ℝ) :
    ContDiff ℝ 2 (P.reducedLagXU y z) :=
  ContDiff.sum fun i _ ↦ (P.contDiff_blockLag i (y i) (z i)).comp (pairXUCLM N nx nu i).contDiff

/-- Hessian of the Lagrangian `W = ∇²_{(x, u)} L(x, u, s; y, z)` on `BlockFullVar N nx nu`,
defined via `Optimization.hessianMatrix`. -/
noncomputable def lagrangianHessian (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ)
    (y : Fin N → Fin nx → ℝ) (z : Fin N → Fin m → ℝ) :
    Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ :=
  hessianMatrix (P.reducedLagXU y z) (WithLp.toLp 2 (packXU x u))

/-- Symmetry `Wᵀ = W` of `P.lagrangianHessian x u y z` under the `C^2` assumptions on
`f_i, g_i, h_i`, proved directly from `Optimization.hessianMatrix_isSymm`. -/
theorem isSymm_lagrangianHessian (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ)
    (y : Fin N → Fin nx → ℝ) (z : Fin N → Fin m → ℝ) :
    (P.lagrangianHessian x u y z).IsSymm :=
  hessianMatrix_isSymm (P.contDiff_reducedLagXU y z).contDiffAt

/-- State-state block `W_{x_i x_i}` of the Lagrangian Hessian for scenario `i`. -/
noncomputable def blockHessXX (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ)
    (y_i : Fin nx → ℝ) (z_i : Fin m → ℝ) : Matrix (Fin nx) (Fin nx) ℝ :=
  Matrix.of fun j₁ j₂ ↦
    fderiv ℝ (fderiv ℝ (P.blockLag i y_i z_i)) (x_i, u)
      (Pi.single j₁ (1 : ℝ), 0) (Pi.single j₂ (1 : ℝ), 0)

@[simp, grind =] theorem blockHessXX_apply (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ)
    (y_i : Fin nx → ℝ) (z_i : Fin m → ℝ) (j₁ j₂ : Fin nx) :
    P.blockHessXX i x_i u y_i z_i j₁ j₂ =
      fderiv ℝ (fderiv ℝ (P.blockLag i y_i z_i)) (x_i, u)
        (Pi.single j₁ (1 : ℝ), 0) (Pi.single j₂ (1 : ℝ), 0) := rfl

/-- State-control block `W_{x_i u}` of the Lagrangian Hessian for scenario `i`. -/
noncomputable def blockHessXU (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ)
    (y_i : Fin nx → ℝ) (z_i : Fin m → ℝ) : Matrix (Fin nx) (Fin nu) ℝ :=
  Matrix.of fun j k ↦
    fderiv ℝ (fderiv ℝ (P.blockLag i y_i z_i)) (x_i, u)
      (Pi.single j (1 : ℝ), 0) (0, Pi.single k (1 : ℝ))

@[simp, grind =] theorem blockHessXU_apply (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ)
    (y_i : Fin nx → ℝ) (z_i : Fin m → ℝ) (j : Fin nx) (k : Fin nu) :
    P.blockHessXU i x_i u y_i z_i j k =
      fderiv ℝ (fderiv ℝ (P.blockLag i y_i z_i)) (x_i, u)
        (Pi.single j (1 : ℝ), 0) (0, Pi.single k (1 : ℝ)) := rfl

/-- Control-state block `W_{u x_i}` of the Lagrangian Hessian for scenario `i`. -/
noncomputable def blockHessUX (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ)
    (y_i : Fin nx → ℝ) (z_i : Fin m → ℝ) : Matrix (Fin nu) (Fin nx) ℝ :=
  Matrix.of fun k j ↦
    fderiv ℝ (fderiv ℝ (P.blockLag i y_i z_i)) (x_i, u)
      (0, Pi.single k (1 : ℝ)) (Pi.single j (1 : ℝ), 0)

@[simp, grind =] theorem blockHessUX_apply (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ)
    (y_i : Fin nx → ℝ) (z_i : Fin m → ℝ) (k : Fin nu) (j : Fin nx) :
    P.blockHessUX i x_i u y_i z_i k j =
      fderiv ℝ (fderiv ℝ (P.blockLag i y_i z_i)) (x_i, u)
        (0, Pi.single k (1 : ℝ)) (Pi.single j (1 : ℝ), 0) := rfl

/-- Per-scenario contribution `W_{uu}^i` to `W_{uu} = ∑ i, W_{uu}^i`. -/
noncomputable def blockHessUUi (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ)
    (y_i : Fin nx → ℝ) (z_i : Fin m → ℝ) : Matrix (Fin nu) (Fin nu) ℝ :=
  Matrix.of fun k₁ k₂ ↦
    fderiv ℝ (fderiv ℝ (P.blockLag i y_i z_i)) (x_i, u)
      (0, Pi.single k₁ (1 : ℝ)) (0, Pi.single k₂ (1 : ℝ))

@[simp, grind =] theorem blockHessUUi_apply (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ)
    (y_i : Fin nx → ℝ) (z_i : Fin m → ℝ) (k₁ k₂ : Fin nu) :
    P.blockHessUUi i x_i u y_i z_i k₁ k₂ =
      fderiv ℝ (fderiv ℝ (P.blockLag i y_i z_i)) (x_i, u)
        (0, Pi.single k₁ (1 : ℝ)) (0, Pi.single k₂ (1 : ℝ)) := rfl

private lemma second_fderiv_reducedLagXU (y : Fin N → Fin nx → ℝ) (z : Fin N → Fin m → ℝ)
    (w v₁ v₂ : EuclideanSpace ℝ (BlockFullVar N nx nu)) :
    fderiv ℝ (fderiv ℝ (P.reducedLagXU y z)) w v₁ v₂ =
      ∑ i : Fin N,
        fderiv ℝ (fderiv ℝ (P.blockLag i (y i) (z i))) (pairXUCLM N nx nu i w)
          (pairXUCLM N nx nu i v₁) (pairXUCLM N nx nu i v₂) := by
  have h1 : ∀ w' : EuclideanSpace ℝ (BlockFullVar N nx nu),
      fderiv ℝ (P.reducedLagXU y z) w' =
        ∑ i : Fin N,
          (fderiv ℝ (P.blockLag i (y i) (z i)) (pairXUCLM N nx nu i w')).comp
            (pairXUCLM N nx nu i) := fun w' ↦ by
    have hsum : HasFDerivAt
        (fun z' ↦ ∑ i ∈ Finset.univ, P.blockLag i (y i) (z i) (pairXUCLM N nx nu i z'))
        (∑ i ∈ Finset.univ,
          (fderiv ℝ (P.blockLag i (y i) (z i)) (pairXUCLM N nx nu i w')).comp
            (pairXUCLM N nx nu i)) w' :=
      HasFDerivAt.fun_sum fun i _ ↦
        ((((P.contDiff_blockLag i (y i) (z i)).differentiable (by norm_num) _).hasFDerivAt).comp
          w' (pairXUCLM N nx nu i).hasFDerivAt)
    exact hsum.fderiv
  have hterm : ∀ i : Fin N,
      HasFDerivAt
        (fun w' ↦
          (fderiv ℝ (P.blockLag i (y i) (z i)) (pairXUCLM N nx nu i w')).comp
            (pairXUCLM N nx nu i))
        ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (BlockFullVar N nx nu))
            ((Fin nx → ℝ) × (Fin nu → ℝ)) ℝ).flip (pairXUCLM N nx nu i) ∘L
          ((fderiv ℝ (fderiv ℝ (P.blockLag i (y i) (z i))) (pairXUCLM N nx nu i w)).comp
            (pairXUCLM N nx nu i))) w := fun i ↦ by
    have hinner : DifferentiableAt ℝ (fderiv ℝ (P.blockLag i (y i) (z i)))
        (pairXUCLM N nx nu i w) :=
      ((P.contDiff_blockLag i (y i) (z i)).contDiffAt.fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero
    have hcomp := hinner.hasFDerivAt.comp w (pairXUCLM N nx nu i).hasFDerivAt
    let post := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (BlockFullVar N nx nu))
      ((Fin nx → ℝ) × (Fin nu → ℝ)) ℝ).flip (pairXUCLM N nx nu i)
    exact post.hasFDerivAt.comp w hcomp
  have h2 : fderiv ℝ (fderiv ℝ (P.reducedLagXU y z)) w =
      ∑ i : Fin N,
        ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (BlockFullVar N nx nu))
            ((Fin nx → ℝ) × (Fin nu → ℝ)) ℝ).flip (pairXUCLM N nx nu i) ∘L
          ((fderiv ℝ (fderiv ℝ (P.blockLag i (y i) (z i))) (pairXUCLM N nx nu i w)).comp
            (pairXUCLM N nx nu i))) := by
    rw [show fderiv ℝ (P.reducedLagXU y z) = fun w' ↦
      ∑ i : Fin N,
        (fderiv ℝ (P.blockLag i (y i) (z i)) (pairXUCLM N nx nu i w')).comp
          (pairXUCLM N nx nu i) from funext h1]
    exact (HasFDerivAt.fun_sum fun i _ ↦ hterm i).fderiv
  rw [h2, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ rfl

/-- **Block-angular structure of `W = P.lagrangianHessian x u y z`**:
diagonal blocks `W_{x_i x_i}` (`0` for `i ≠ i'`), off-diagonal borders `W_{x_i u}`, `W_{u x_i}`,
and `W_{uu} = ∑ i, W_{uu}^i`. -/
theorem lagrangianHessian_block (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ)
    (y : Fin N → Fin nx → ℝ) (z : Fin N → Fin m → ℝ) :
    (∀ i₁ i₂ j₁ j₂, P.lagrangianHessian x u y z (Sum.inl (i₁, j₁)) (Sum.inl (i₂, j₂)) =
      if i₁ = i₂ then P.blockHessXX i₁ (x i₁) u (y i₁) (z i₁) j₁ j₂ else 0) ∧
    (∀ i j k, P.lagrangianHessian x u y z (Sum.inl (i, j)) (Sum.inr k) =
      P.blockHessXU i (x i) u (y i) (z i) j k) ∧
    (∀ k i j, P.lagrangianHessian x u y z (Sum.inr k) (Sum.inl (i, j)) =
      P.blockHessUX i (x i) u (y i) (z i) k j) ∧
    (∀ k₁ k₂, P.lagrangianHessian x u y z (Sum.inr k₁) (Sum.inr k₂) =
      ∑ i : Fin N, P.blockHessUUi i (x i) u (y i) (z i) k₁ k₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i₁ i₂ j₁ j₂
    simp only [lagrangianHessian, hessianMatrix_apply, second_fderiv_reducedLagXU,
      pairXUCLM_apply_packXU, pairXUCLM_single_inl]
    by_cases hi : i₁ = i₂
    · subst hi
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single i₁]
      · simp [blockHessXX]
      · intro i' _ hi'
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi']
        change (fderiv ℝ (fderiv ℝ (P.blockLag i' (y i') (z i'))) (x i', u)) 0
          (if i' = i₁ then (Pi.single j₂ (1 : ℝ), 0) else (0, 0)) = 0
        simp
      · intro hi_mem; exact (hi_mem (Finset.mem_univ _)).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      refine Finset.sum_eq_zero fun i' _ ↦ ?_
      by_cases h1 : i' = i₁
      · subst h1
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
        change (fderiv ℝ (fderiv ℝ (P.blockLag i' (y i') (z i'))) (x i', u))
          (Pi.single j₁ (1 : ℝ), 0) 0 = 0
        simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
        change (fderiv ℝ (fderiv ℝ (P.blockLag i' (y i') (z i'))) (x i', u)) 0
          (if i' = i₂ then (Pi.single j₂ (1 : ℝ), 0) else (0, 0)) = 0
        simp
  · intro i j k
    simp only [lagrangianHessian, hessianMatrix_apply, second_fderiv_reducedLagXU,
      pairXUCLM_apply_packXU, pairXUCLM_single_inl, pairXUCLM_single_inr]
    rw [Finset.sum_eq_single i]
    · simp [blockHessXU]
    · intro i' _ hi'
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi']
      change (fderiv ℝ (fderiv ℝ (P.blockLag i' (y i') (z i'))) (x i', u)) 0
        (0, Pi.single k (1 : ℝ)) = 0
      simp
    · intro hi_mem; exact (hi_mem (Finset.mem_univ _)).elim
  · intro k i j
    simp only [lagrangianHessian, hessianMatrix_apply, second_fderiv_reducedLagXU,
      pairXUCLM_apply_packXU, pairXUCLM_single_inr, pairXUCLM_single_inl]
    rw [Finset.sum_eq_single i]
    · simp [blockHessUX]
    · intro i' _ hi'
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi']
      change (fderiv ℝ (fderiv ℝ (P.blockLag i' (y i') (z i'))) (x i', u))
        (0, Pi.single k (1 : ℝ)) 0 = 0
      simp
    · intro hi_mem; exact (hi_mem (Finset.mem_univ _)).elim
  · intro k₁ k₂
    simp only [lagrangianHessian, hessianMatrix_apply, second_fderiv_reducedLagXU,
      pairXUCLM_apply_packXU, pairXUCLM_single_inr, blockHessUUi, Matrix.of_apply]

end Formulations

end BlockNLP

end Papers.arxiv_2301_04869
