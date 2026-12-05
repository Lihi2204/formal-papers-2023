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

public import Papers.arxiv_2301_04869.ProblemFormulation
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full-Space KKT Conditions, Barrier Homotopy, Augmented Linear System, and Arrowhead Reordering

Formalization of Section 2.2 of Pacaud, Schanen, Shin, Maldonado, and Anitescu, *"Parallel
Interior-Point Solver for Block-Structured Nonlinear Programs on SIMD/GPU Architectures"*
(`arXiv:2301.04869`, 2023-01-12) inside `namespace Papers.arxiv_2301_04869`:

1. **Full-space KKT conditions and homotopy system**:
   - `BlockNLP.gradObjX`, `BlockNLP.gradObjU`, `BlockNLP.IsFullSpaceKKT`
     (`\eqref{eq:kkt:fullspace}`), proved equivalent to `Optimization.NonlinearProgram.IsKKTPoint`
     on `slackedProgram` (`BlockNLP.isFullSpaceKKT_iff_isKKTPoint`).
   - `BlockNLP.IsHomotopyKKT` for the barrier homotopy parameterized by `μ > 0`.
2. **Augmented linear KKT system and repaired block-angular arrowhead reordering**:
   - `IsAugmentedKKTSol` for `\eqref{eq:kkt:augmented}`.
   - Repaired block-angular arrowhead system `IsArrowheadKKTSol` (`\eqref{eq:kkt:arrowheadsystem}`
     with `A_0 = W_{uu} + Σ_u` and 4-column `B_i = [W_{x_i u}ᵀ, 0, (G_u^i)ᵀ, (H_u^i)ᵀ]`), proved
     `iff` equivalent to `IsAugmentedKKTSol` (`isAugmentedKKTSol_iff_isArrowheadKKTSol`),
     alongside `exists_counterexample_paperArrowhead_ne_augmented` disproving the literal
     `\eqref{eq:kkt:arrowheadsystem}` formula that omits `Σ_u` from `A_0` and the slack block from
     `B_i`.

## Main declarations

- `BlockNLP.gradObjX`, `BlockNLP.gradObjU`, `BlockNLP.IsFullSpaceKKT`,
  `BlockNLP.isFullSpaceKKT_iff_isKKTPoint`, `BlockNLP.IsHomotopyKKT`.
- `IsAugmentedKKTSol`, `BlockArrowIdx`, `arrowheadDiagBlock`, `arrowheadLinkBlock`,
  `IsArrowheadKKTSol`, `isAugmentedKKTSol_iff_isArrowheadKKTSol`,
  `exists_counterexample_paperArrowhead_ne_augmented`.

## Source correspondence

- `main.tex` (`arXiv:2301.04869`, Section 2.2, lines 315–439):
  - Eq. `\eqref{eq:kkt:fullspace}`: `BlockNLP.IsFullSpaceKKT`,
    `BlockNLP.isFullSpaceKKT_iff_isKKTPoint`.
  - Homotopy KKT & Eq. `\eqref{eq:kkt:augmented}`: `BlockNLP.IsHomotopyKKT`, `IsAugmentedKKTSol`.
  - Eq. `\eqref{eq:kkt:arrowheadsystem}`: repaired `IsArrowheadKKTSol`,
    `isAugmentedKKTSol_iff_isArrowheadKKTSol`, and
    `exists_counterexample_paperArrowhead_ne_augmented`.

## Formalization Notes

- Eq. `\eqref{eq:kkt:arrowheadsystem}` (`main.tex` lines 420–434) omits `Σ_u` from `A_0 = W_{uu}`
  and omits the `p_s^i` slack column from `B_i`. Disproved on `N = 1, nx = 1, nu = 1, m = 1` in
  `exists_counterexample_paperArrowhead_ne_augmented` and repaired in `IsArrowheadKKTSol`.
-/

@[expose] public section

namespace Papers.arxiv_2301_04869

open Matrix Optimization
open scoped BigOperators

namespace BlockNLP

section FullSpaceKKT

variable {N nx nu m : ℕ} (P : BlockNLP N nx nu m)

/-- Stationarity gradient of `P.obj i` with respect to `x_i` (`∇_x f_i`). -/
noncomputable def gradObjX (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) (j : Fin nx) : ℝ :=
  fderiv ℝ (P.obj i) (x_i, u) (Pi.single j (1 : ℝ), 0)

@[simp] theorem gradObjX_apply (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) (j : Fin nx) :
    P.gradObjX i x_i u j = fderiv ℝ (P.obj i) (x_i, u) (Pi.single j (1 : ℝ), 0) :=
  rfl

/-- Stationarity gradient of `P.obj i` with respect to `u` (`∇_u f_i`). -/
noncomputable def gradObjU (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) (k : Fin nu) : ℝ :=
  fderiv ℝ (P.obj i) (x_i, u) (0, Pi.single k (1 : ℝ))

@[simp] theorem gradObjU_apply (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) (k : Fin nu) :
    P.gradObjU i x_i u k = fderiv ℝ (P.obj i) (x_i, u) (0, Pi.single k (1 : ℝ)) :=
  rfl

/-- Full-space KKT conditions `\eqref{eq:kkt:fullspace}` for `\eqref{eq:slackedproblem}`:
stationarity in `x_i`, `u`, and `s_i` (`z_i - ν_i = 0`), primal feasibility `g_i = 0`,
`h_i + s_i = 0`, and complementarity with nonnegativity. -/
def IsFullSpaceKKT (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ) (s : Fin N → Fin m → ℝ)
    (y : Fin N → Fin nx → ℝ) (z : Fin N → Fin m → ℝ)
    (lam : Fin nu → ℝ) (kappa : Fin N → Fin nx → ℝ) (nu_mul : Fin N → Fin m → ℝ) : Prop :=
  (∀ i, P.gradObjX i (x i) u + (P.blockEqJacX i (x i) u)ᵀ *ᵥ y i +
      (P.blockIneqJacX i (x i) u)ᵀ *ᵥ z i - kappa i = 0) ∧
  ((∑ i : Fin N, (P.gradObjU i (x i) u + (P.blockEqJacU i (x i) u)ᵀ *ᵥ y i +
      (P.blockIneqJacU i (x i) u)ᵀ *ᵥ z i)) - lam = 0) ∧
  (∀ i, z i - nu_mul i = 0) ∧
  (∀ i, P.eqCon i (x i, u) = 0) ∧
  (∀ i, P.ineqCon i (x i, u) + s i = 0) ∧
  (∀ i j, x i j * kappa i j = 0 ∧ 0 ≤ x i j ∧ 0 ≤ kappa i j) ∧
  (∀ i r, s i r * nu_mul i r = 0 ∧ 0 ≤ s i r ∧ 0 ≤ nu_mul i r) ∧
  (∀ k, u k * lam k = 0 ∧ 0 ≤ u k ∧ 0 ≤ lam k)

private lemma fderiv_slackObj_single (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ)
    (s : Fin N → Fin m → ℝ) :
    (∀ i j, fderiv ℝ P.slackedProgram.obj (WithLp.toLp 2 (packXUS x u s))
      (EuclideanSpace.single (Sum.inl (i, j)) (1 : ℝ)) = P.gradObjX i (x i) u j) ∧
    (∀ k, fderiv ℝ P.slackedProgram.obj (WithLp.toLp 2 (packXUS x u s))
      (EuclideanSpace.single (Sum.inr (Sum.inl k)) (1 : ℝ)) =
      ∑ i : Fin N, P.gradObjU i (x i) u k) ∧
    (∀ i r, fderiv ℝ P.slackedProgram.obj (WithLp.toLp 2 (packXUS x u s))
      (EuclideanSpace.single (Sum.inr (Sum.inr (i, r))) (1 : ℝ)) = 0) := by
  let w : EuclideanSpace ℝ (BlockSlackVar N nx nu m) := WithLp.toLp 2 (packXUS x u s)
  have hterm : ∀ i' : Fin N,
      HasFDerivAt (fun v : EuclideanSpace ℝ (BlockSlackVar N nx nu m) ↦
        P.obj i' (pairSlackXUCLM N nx nu m i' v))
        ((fderiv ℝ (P.obj i') (pairSlackXUCLM N nx nu m i' w)).comp
          (pairSlackXUCLM N nx nu m i')) w :=
    fun i' ↦ (((P.contDiff_obj i').differentiable (by norm_num) _).hasFDerivAt).comp w
      (pairSlackXUCLM N nx nu m i').hasFDerivAt
  have hsum : fderiv ℝ P.slackedProgram.obj w =
      ∑ i' : Fin N,
        (fderiv ℝ (P.obj i') (pairSlackXUCLM N nx nu m i' w)).comp
          (pairSlackXUCLM N nx nu m i') := by
    have hobj_eq : P.slackedProgram.obj =
        fun v ↦ ∑ i' : Fin N, P.obj i' (pairSlackXUCLM N nx nu m i' v) := rfl
    rw [hobj_eq]
    exact (HasFDerivAt.fun_sum fun i' _ ↦ hterm i').fderiv
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [hsum, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · simp only [ContinuousLinearMap.comp_apply, pairSlackXUCLM_single_inl, ↓reduceIte]; rfl
    · intro i' _ hi'
      simp only [ContinuousLinearMap.comp_apply, pairSlackXUCLM_single_inl,
        ite_eq_right_iff.mpr fun h ↦ absurd h hi']
      change (fderiv ℝ (P.obj i') (pairSlackXUCLM N nx nu m i' w)) 0 = 0
      simp
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro k
    rw [hsum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, pairSlackXUCLM_single_inr_inl]; rfl
  · intro i r
    rw [hsum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i' _ ↦ ?_
    simp [pairSlackXUCLM_single_inr_inr]

private lemma fderiv_slackEq_single (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ)
    (s : Fin N → Fin m → ℝ) :
    (∀ i j₁ i' j₂, fderiv ℝ (P.slackedProgram.eqCon (Sum.inl (i, j₁)))
      (WithLp.toLp 2 (packXUS x u s)) (EuclideanSpace.single (Sum.inl (i', j₂)) (1 : ℝ)) =
        if i' = i then P.blockEqJacX i (x i) u j₁ j₂ else 0) ∧
    (∀ i j₁ k, fderiv ℝ (P.slackedProgram.eqCon (Sum.inl (i, j₁)))
      (WithLp.toLp 2 (packXUS x u s)) (EuclideanSpace.single (Sum.inr (Sum.inl k)) (1 : ℝ)) =
        P.blockEqJacU i (x i) u j₁ k) ∧
    (∀ i j₁ i' r', fderiv ℝ (P.slackedProgram.eqCon (Sum.inl (i, j₁)))
      (WithLp.toLp 2 (packXUS x u s))
      (EuclideanSpace.single (Sum.inr (Sum.inr (i', r'))) (1 : ℝ)) = 0) ∧
    (∀ i r i' j₂, fderiv ℝ (P.slackedProgram.eqCon (Sum.inr (i, r)))
      (WithLp.toLp 2 (packXUS x u s)) (EuclideanSpace.single (Sum.inl (i', j₂)) (1 : ℝ)) =
        if i' = i then P.blockIneqJacX i (x i) u r j₂ else 0) ∧
    (∀ i r k, fderiv ℝ (P.slackedProgram.eqCon (Sum.inr (i, r)))
      (WithLp.toLp 2 (packXUS x u s)) (EuclideanSpace.single (Sum.inr (Sum.inl k)) (1 : ℝ)) =
        P.blockIneqJacU i (x i) u r k) ∧
    (∀ i r i' r', fderiv ℝ (P.slackedProgram.eqCon (Sum.inr (i, r)))
      (WithLp.toLp 2 (packXUS x u s))
      (EuclideanSpace.single (Sum.inr (Sum.inr (i', r'))) (1 : ℝ)) =
        if i' = i ∧ r' = r then 1 else 0) := by
  let w : EuclideanSpace ℝ (BlockSlackVar N nx nu m) := WithLp.toLp 2 (packXUS x u s)
  have hf_eq : ∀ i j₁ v,
      fderiv ℝ (P.slackedProgram.eqCon (Sum.inl (i, j₁))) w v =
        fderiv ℝ (P.eqCon i) (x i, u) (pairSlackXUCLM N nx nu m i v) j₁ := fun i j₁ v ↦ by
    let proj_j := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin nx ↦ ℝ) j₁
    have hg := (((P.contDiff_eqCon i).differentiable (by norm_num) _).hasFDerivAt).comp w
      (pairSlackXUCLM N nx nu m i).hasFDerivAt
    have hp := proj_j.hasFDerivAt.comp w hg
    have heq : ⇑proj_j ∘ P.eqCon i ∘ ⇑(pairSlackXUCLM N nx nu m i) =
        P.slackedProgram.eqCon (Sum.inl (i, j₁)) := rfl
    rw [← heq, hp.fderiv]; rfl
  have hf_ineq : ∀ i r v,
      fderiv ℝ (P.slackedProgram.eqCon (Sum.inr (i, r))) w v =
        fderiv ℝ (P.ineqCon i) (x i, u) (pairSlackXUCLM N nx nu m i v) r +
          v (Sum.inr (Sum.inr (i, r))) := fun i r v ↦ by
    let proj_r := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) r
    have hh := (((P.contDiff_ineqCon i).differentiable (by norm_num) _).hasFDerivAt).comp w
      (pairSlackXUCLM N nx nu m i).hasFDerivAt
    have hp := (proj_r.hasFDerivAt.comp w hh).add
      (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inr (i, r)))).hasFDerivAt
    have heq : ⇑proj_r ∘ P.ineqCon i ∘ ⇑(pairSlackXUCLM N nx nu m i) +
          ⇑(EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inr (i, r)))) =
        P.slackedProgram.eqCon (Sum.inr (i, r)) := rfl
    rw [← heq, hp.fderiv]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j₁ i' j₂
    rw [hf_eq, pairSlackXUCLM_single_inl]
    by_cases hi : i' = i
    · subst hi
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, BlockNLP.blockEqJacX_apply]
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi]
      change (fderiv ℝ (P.eqCon i) (x i, u)) 0 j₁ = 0
      simp
  · intro i j₁ k; rw [hf_eq, pairSlackXUCLM_single_inr_inl]; rfl
  · intro i j₁ i' r'; rw [hf_eq, pairSlackXUCLM_single_inr_inr]; simp
  · intro i r i' j₂
    rw [hf_ineq, pairSlackXUCLM_single_inl]
    have hs0 : (EuclideanSpace.single (Sum.inl (i', j₂)) (1 : ℝ) :
        EuclideanSpace ℝ (BlockSlackVar N nx nu m)) (Sum.inr (Sum.inr (i, r))) = 0 := by
      rw [euclideanSpace_single_apply]; simp
    rw [hs0, add_zero]
    by_cases hi : i' = i
    · subst hi
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, BlockNLP.blockIneqJacX_apply]
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi]
      change (fderiv ℝ (P.ineqCon i) (x i, u)) 0 r = 0
      simp
  · intro i r k
    rw [hf_ineq, pairSlackXUCLM_single_inr_inl]
    have hs0 : (EuclideanSpace.single (Sum.inr (Sum.inl k)) (1 : ℝ) :
        EuclideanSpace ℝ (BlockSlackVar N nx nu m)) (Sum.inr (Sum.inr (i, r))) = 0 := by
      rw [euclideanSpace_single_apply]; simp
    rw [hs0, add_zero]; rfl
  · intro i r i' r'
    rw [hf_ineq, pairSlackXUCLM_single_inr_inr, map_zero, Pi.zero_apply, zero_add]
    change (EuclideanSpace.single (Sum.inr (Sum.inr (i', r'))) (1 : ℝ) :
      EuclideanSpace ℝ (BlockSlackVar N nx nu m)) (Sum.inr (Sum.inr (i, r))) =
        if i' = i ∧ r' = r then 1 else 0
    rw [euclideanSpace_single_apply]
    by_cases hi : i' = i <;> by_cases hr : r' = r <;> simp [hi, hr, Ne.symm]

/-- **Equivalence between `\eqref{eq:kkt:fullspace}` and
`Optimization.NonlinearProgram.IsKKTPoint`**:
`(x, u, s, y, z, lam, kappa, nu_mul)` satisfies `P.IsFullSpaceKKT` if and only if
`(x, u, s)` with equality multipliers `Sum.elim (-y) (-z)` and bound multipliers
`Sum.elim kappa (Sum.elim lam nu_mul)` satisfies `P.slackedProgram.IsKKTPoint`. -/
theorem isFullSpaceKKT_iff_isKKTPoint (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ)
    (s : Fin N → Fin m → ℝ) (y : Fin N → Fin nx → ℝ) (z : Fin N → Fin m → ℝ)
    (lam : Fin nu → ℝ) (kappa : Fin N → Fin nx → ℝ) (nu_mul : Fin N → Fin m → ℝ) :
    P.IsFullSpaceKKT x u s y z lam kappa nu_mul ↔
      P.slackedProgram.IsKKTPoint (WithLp.toLp 2 (packXUS x u s))
        (Sum.elim (fun p ↦ -y p.1 p.2) (fun p ↦ -z p.1 p.2))
        (Sum.elim (Function.uncurry kappa) (Sum.elim lam (Function.uncurry nu_mul))) := by
  let w : EuclideanSpace ℝ (BlockSlackVar N nx nu m) := WithLp.toLp 2 (packXUS x u s)
  let eqMul : ((Fin N × Fin nx) ⊕ (Fin N × Fin m)) → ℝ :=
    Sum.elim (fun p ↦ -y p.1 p.2) (fun p ↦ -z p.1 p.2)
  let bndMul : BlockSlackVar N nx nu m → ℝ :=
    Sum.elim (Function.uncurry kappa) (Sum.elim lam (Function.uncurry nu_mul))
  obtain ⟨hf_x, hf_u, hf_s⟩ := P.fderiv_slackObj_single x u s
  obtain ⟨hg_x, hg_u, hg_s, hh_x, hh_u, hh_s⟩ := P.fderiv_slackEq_single x u s
  have hstat_equiv :
      ((∀ i, P.gradObjX i (x i) u + (P.blockEqJacX i (x i) u)ᵀ *ᵥ y i +
          (P.blockIneqJacX i (x i) u)ᵀ *ᵥ z i - kappa i = 0) ∧
        ((∑ i : Fin N, (P.gradObjU i (x i) u + (P.blockEqJacU i (x i) u)ᵀ *ᵥ y i +
          (P.blockIneqJacU i (x i) u)ᵀ *ᵥ z i)) - lam = 0) ∧
        (∀ i, z i - nu_mul i = 0)) ↔
      (fderiv ℝ P.slackedProgram.obj w - (∑ p, eqMul p • fderiv ℝ (P.slackedProgram.eqCon p) w) -
          (∑ b, bndMul b • fderiv ℝ (P.slackedProgram.ineqCon b) w) = 0) := by
    have hineq_fderiv : ∀ (b b' : BlockSlackVar N nx nu m),
        fderiv ℝ (P.slackedProgram.ineqCon b) w (EuclideanSpace.single b' (1 : ℝ)) =
          if b = b' then 1 else 0 := fun b b' ↦ by
      have hp : HasFDerivAt (P.slackedProgram.ineqCon b) (EuclideanSpace.proj (𝕜 := ℝ) b) w :=
        (EuclideanSpace.proj (𝕜 := ℝ) b).hasFDerivAt
      rw [hp.fderiv]
      change (EuclideanSpace.single b' (1 : ℝ) : EuclideanSpace ℝ (BlockSlackVar N nx nu m)) b =
        if b = b' then 1 else 0
      rw [euclideanSpace_single_apply, eq_comm]
    have hbasis : ∀ L : StrongDual ℝ (EuclideanSpace ℝ (BlockSlackVar N nx nu m)),
        L = 0 ↔ ∀ b, L (EuclideanSpace.single b (1 : ℝ)) = 0 := fun L ↦ by
      refine ⟨fun h0 b ↦ by rw [h0]; rfl, fun hb ↦ ?_⟩
      ext v
      have hv : v = ∑ b, v b • EuclideanSpace.single b (1 : ℝ) := by
        ext b'
        change v b' =
          (∑ b, v b • (EuclideanSpace.single b (1 : ℝ) :
            EuclideanSpace ℝ (BlockSlackVar N nx nu m))) b'
        rw [WithLp.ofLp_sum]
        simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
        have hs : ∀ b : BlockSlackVar N nx nu m,
            v b * (EuclideanSpace.single b (1 : ℝ) :
              EuclideanSpace ℝ (BlockSlackVar N nx nu m)) b' =
              if b = b' then v b' else 0 := fun b ↦ by
          rw [euclideanSpace_single_apply]
          by_cases hbb : b = b'
          · subst hbb; simp
          · simp [hbb, Ne.symm hbb]
        simp only [hs, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hv, map_sum]
      exact Finset.sum_eq_zero fun b _ ↦ by rw [map_smul, hb b, smul_zero]
    rw [hbasis]
    have heval : ∀ b' : BlockSlackVar N nx nu m,
        (fderiv ℝ P.slackedProgram.obj w -
            (∑ p, eqMul p • fderiv ℝ (P.slackedProgram.eqCon p) w) -
            (∑ b, bndMul b • fderiv ℝ (P.slackedProgram.ineqCon b) w))
          (EuclideanSpace.single b' (1 : ℝ)) =
        fderiv ℝ P.slackedProgram.obj w (EuclideanSpace.single b' (1 : ℝ)) -
          (∑ p, eqMul p * fderiv ℝ (P.slackedProgram.eqCon p) w
            (EuclideanSpace.single b' (1 : ℝ))) -
          bndMul b' := fun b' ↦ by
      simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply,
        smul_apply, smul_eq_mul, hineq_fderiv, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [heval]
    have hsl_x : ∀ i j,
        fderiv ℝ P.slackedProgram.obj w (EuclideanSpace.single (Sum.inl (i, j)) (1 : ℝ)) -
          (∑ p, eqMul p * fderiv ℝ (P.slackedProgram.eqCon p) w
            (EuclideanSpace.single (Sum.inl (i, j)) (1 : ℝ))) -
          bndMul (Sum.inl (i, j)) =
        P.gradObjX i (x i) u j + ((P.blockEqJacX i (x i) u)ᵀ *ᵥ y i) j +
          ((P.blockIneqJacX i (x i) u)ᵀ *ᵥ z i) j - kappa i j := fun i j ↦ by
      change fderiv ℝ P.slackedProgram.obj (WithLp.toLp 2 (packXUS x u s))
          (EuclideanSpace.single (Sum.inl (i, j)) (1 : ℝ)) -
          (∑ p, eqMul p * fderiv ℝ (P.slackedProgram.eqCon p) (WithLp.toLp 2 (packXUS x u s))
            (EuclideanSpace.single (Sum.inl (i, j)) (1 : ℝ))) -
          bndMul (Sum.inl (i, j)) = _
      rw [hf_x i j, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [hg_x _ _ i j, hh_x _ _ i j]
      have hsy : (∑ x₁ : Fin N, ∑ x₂ : Fin nx,
          eqMul (Sum.inl (x₁, x₂)) * (if i = x₁ then P.blockEqJacX x₁ (x x₁) u x₂ j else 0)) =
          -(∑ x₂ : Fin nx, y i x₂ * P.blockEqJacX i (x i) u x₂ j) := by
        rw [Finset.sum_eq_single i]
        · simp [eqMul, neg_mul, Finset.sum_neg_distrib]
        · intro i' _ hi'; simp [hi'.symm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hsz : (∑ x₁ : Fin N, ∑ x₂ : Fin m,
          eqMul (Sum.inr (x₁, x₂)) *
            (if i = x₁ then P.blockIneqJacX x₁ (x x₁) u x₂ j else 0)) =
          -(∑ x₂ : Fin m, z i x₂ * P.blockIneqJacX i (x i) u x₂ j) := by
        rw [Finset.sum_eq_single i]
        · simp [eqMul, neg_mul, Finset.sum_neg_distrib]
        · intro i' _ hi'; simp [hi'.symm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hsy, hsz]
      simp only [bndMul, Sum.elim_inl, Function.uncurry_apply_pair,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      have hy_comm : (∑ j₁ : Fin nx, y i j₁ * P.blockEqJacX i (x i) u j₁ j) =
          ∑ j₁ : Fin nx, P.blockEqJacX i (x i) u j₁ j * y i j₁ :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hz_comm : (∑ r : Fin m, z i r * P.blockIneqJacX i (x i) u r j) =
          ∑ r : Fin m, P.blockIneqJacX i (x i) u r j * z i r :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hy_comm, hz_comm]; ring
    have hsl_u : ∀ k,
        fderiv ℝ P.slackedProgram.obj w (EuclideanSpace.single (Sum.inr (Sum.inl k)) (1 : ℝ)) -
          (∑ p, eqMul p * fderiv ℝ (P.slackedProgram.eqCon p) w
            (EuclideanSpace.single (Sum.inr (Sum.inl k)) (1 : ℝ))) -
          bndMul (Sum.inr (Sum.inl k)) =
        (∑ i : Fin N, (P.gradObjU i (x i) u k + ((P.blockEqJacU i (x i) u)ᵀ *ᵥ y i) k +
          ((P.blockIneqJacU i (x i) u)ᵀ *ᵥ z i) k)) - lam k := fun k ↦ by
      change fderiv ℝ P.slackedProgram.obj (WithLp.toLp 2 (packXUS x u s))
          (EuclideanSpace.single (Sum.inr (Sum.inl k)) (1 : ℝ)) -
          (∑ p, eqMul p * fderiv ℝ (P.slackedProgram.eqCon p) (WithLp.toLp 2 (packXUS x u s))
            (EuclideanSpace.single (Sum.inr (Sum.inl k)) (1 : ℝ))) -
          bndMul (Sum.inr (Sum.inl k)) = _
      rw [hf_u k, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [hg_u _ _ k, hh_u _ _ k]
      simp only [eqMul, bndMul, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.sum_add_distrib]
      have hy_comm : (∑ i : Fin N, ∑ j₁ : Fin nx, y i j₁ * P.blockEqJacU i (x i) u j₁ k) =
          ∑ i : Fin N, ∑ j₁ : Fin nx, P.blockEqJacU i (x i) u j₁ k * y i j₁ :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hz_comm : (∑ i : Fin N, ∑ r : Fin m, z i r * P.blockIneqJacU i (x i) u r k) =
          ∑ i : Fin N, ∑ r : Fin m, P.blockIneqJacU i (x i) u r k * z i r :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hy_comm, hz_comm]; ring
    have hsl_s : ∀ i r,
        fderiv ℝ P.slackedProgram.obj w
          (EuclideanSpace.single (Sum.inr (Sum.inr (i, r))) (1 : ℝ)) -
          (∑ p, eqMul p * fderiv ℝ (P.slackedProgram.eqCon p) w
            (EuclideanSpace.single (Sum.inr (Sum.inr (i, r))) (1 : ℝ))) -
          bndMul (Sum.inr (Sum.inr (i, r))) =
        z i r - nu_mul i r := fun i r ↦ by
      change fderiv ℝ P.slackedProgram.obj (WithLp.toLp 2 (packXUS x u s))
          (EuclideanSpace.single (Sum.inr (Sum.inr (i, r))) (1 : ℝ)) -
          (∑ p, eqMul p * fderiv ℝ (P.slackedProgram.eqCon p) (WithLp.toLp 2 (packXUS x u s))
            (EuclideanSpace.single (Sum.inr (Sum.inr (i, r))) (1 : ℝ))) -
          bndMul (Sum.inr (Sum.inr (i, r))) = _
      rw [hf_s i r, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [hg_s _ _ i r, hh_s _ _ i r]
      simp only [eqMul, bndMul, Sum.elim_inl, Sum.elim_inr, Function.uncurry_apply_pair,
        mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_one]
      have hsum_single :
          (∑ i' : Fin N, ∑ r' : Fin m, if i = i' ∧ r = r' then -z i' r' else 0) = -z i r := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single r]
          · simp
          · intro r' _ hr'; simp [hr'.symm]
          · intro hr; exact (hr (Finset.mem_univ r)).elim
        · intro i' _ hi'; simp [hi'.symm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hsum_single]; ring
    constructor
    · rintro ⟨hx, hu, hz⟩ (⟨i, j⟩ | (k | ⟨i, r⟩))
      · rw [hsl_x i j]; simpa using congr_fun (hx i) j
      · rw [hsl_u k]; simpa [Finset.sum_apply] using congr_fun hu k
      · rw [hsl_s i r]; simpa using congr_fun (hz i) r
    · intro hall
      refine ⟨fun i ↦ funext fun j ↦ ?_, funext fun k ↦ ?_, fun i ↦ funext fun r ↦ ?_⟩
      · have h0 := hall (Sum.inl (i, j)); rw [hsl_x i j] at h0; simpa using h0
      · have h0 := hall (Sum.inr (Sum.inl k)); rw [hsl_u k] at h0; simpa [Finset.sum_apply] using h0
      · have h0 := hall (Sum.inr (Sum.inr (i, r))); rw [hsl_s i r] at h0; simpa using h0
  rw [NonlinearProgram.isKKTPoint_iff, NonlinearProgram.isFeasible_iff, IsFullSpaceKKT]
  have hstat_swap :
      ((∀ i, P.gradObjX i (x i) u + (P.blockEqJacX i (x i) u)ᵀ *ᵥ y i +
          (P.blockIneqJacX i (x i) u)ᵀ *ᵥ z i - kappa i = 0) ∧
        ((∑ i : Fin N, (P.gradObjU i (x i) u + (P.blockEqJacU i (x i) u)ᵀ *ᵥ y i +
          (P.blockIneqJacU i (x i) u)ᵀ *ᵥ z i)) - lam = 0) ∧
        (∀ i, z i - nu_mul i = 0)) ↔
      (fderiv ℝ P.slackedProgram.obj (WithLp.toLp 2 (packXUS x u s)) -
          (∑ p, eqMul p • fderiv ℝ (P.slackedProgram.eqCon p) (WithLp.toLp 2 (packXUS x u s))) -
          (∑ b, bndMul b • fderiv ℝ (P.slackedProgram.ineqCon b) (WithLp.toLp 2 (packXUS x u s))) =
        0) := hstat_equiv
  constructor
  · rintro ⟨hstat1, hstat2, hstat3, hg, hh, hxk, hsn, hul⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_, hstat_swap.mp ⟨hstat1, hstat2, hstat3⟩⟩
    · rintro (⟨i, j⟩ | ⟨i, r⟩)
      · exact congr_fun (hg i) j
      · exact congr_fun (hh i) r
    · rintro (⟨i, j⟩ | (k | ⟨i, r⟩))
      · exact (hxk i j).2.1
      · exact (hul k).2.1
      · exact (hsn i r).2.1
    · rintro (⟨i, j⟩ | (k | ⟨i, r⟩))
      · exact (hxk i j).2.2
      · exact (hul k).2.2
      · exact (hsn i r).2.2
    · rintro (⟨i, j⟩ | (k | ⟨i, r⟩))
      · change kappa i j * x i j = 0; linarith [(hxk i j).1]
      · change lam k * u k = 0; linarith [(hul k).1]
      · change nu_mul i r * s i r = 0; linarith [(hsn i r).1]
  · rintro ⟨⟨heq, hnn⟩, hlam, hcomp, hstat⟩
    obtain ⟨h1, h2, h3⟩ := hstat_swap.mpr hstat
    refine ⟨h1, h2, h3, fun i ↦ funext fun j ↦ heq (Sum.inl (i, j)),
      fun i ↦ funext fun r ↦ heq (Sum.inr (i, r)),
      fun i j ↦ ⟨by linarith [show kappa i j * x i j = 0 from hcomp (Sum.inl (i, j))],
        hnn (Sum.inl (i, j)), hlam (Sum.inl (i, j))⟩,
      fun i r ↦ ⟨by linarith [show nu_mul i r * s i r = 0 from hcomp (Sum.inr (Sum.inr (i, r)))],
        hnn (Sum.inr (Sum.inr (i, r))), hlam (Sum.inr (Sum.inr (i, r)))⟩,
      fun k ↦ ⟨by linarith [show lam k * u k = 0 from hcomp (Sum.inr (Sum.inl k))],
        hnn (Sum.inr (Sum.inl k)), hlam (Sum.inr (Sum.inl k))⟩⟩

/-- Interior-point homotopy KKT system parameterized by barrier parameter `μ > 0`:
strict positivity `x_i, s_i, u, κ_i, ν_i, λ > 0`, stationarity, primal feasibility, and
perturbed complementarity `x_{i, j} κ_{i, j} = μ`, `s_{i, r} ν_{i, r} = μ`, `u_k λ_k = μ`. -/
def IsHomotopyKKT (μ : ℝ) (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ) (s : Fin N → Fin m → ℝ)
    (y : Fin N → Fin nx → ℝ) (z : Fin N → Fin m → ℝ)
    (lam : Fin nu → ℝ) (kappa : Fin N → Fin nx → ℝ) (nu_mul : Fin N → Fin m → ℝ) : Prop :=
  0 < μ ∧
  (∀ i, P.gradObjX i (x i) u + (P.blockEqJacX i (x i) u)ᵀ *ᵥ y i +
      (P.blockIneqJacX i (x i) u)ᵀ *ᵥ z i - kappa i = 0) ∧
  ((∑ i : Fin N, (P.gradObjU i (x i) u + (P.blockEqJacU i (x i) u)ᵀ *ᵥ y i +
      (P.blockIneqJacU i (x i) u)ᵀ *ᵥ z i)) - lam = 0) ∧
  (∀ i, z i - nu_mul i = 0) ∧
  (∀ i, P.eqCon i (x i, u) = 0) ∧
  (∀ i, P.ineqCon i (x i, u) + s i = 0) ∧
  (∀ i j, x i j * kappa i j = μ ∧ 0 < x i j ∧ 0 < kappa i j) ∧
  (∀ i r, s i r * nu_mul i r = μ ∧ 0 < s i r ∧ 0 < nu_mul i r) ∧
  (∀ k, u k * lam k = μ ∧ 0 < u k ∧ 0 < lam k)

end FullSpaceKKT

end BlockNLP

section AugmentedAndArrowhead

/-- Augmented linear KKT system `\eqref{eq:kkt:augmented}`:
`[W + Σ_p, 0, Gᵀ, Hᵀ; 0, Σ_s, 0, I; G, 0, 0, 0; H, I, 0, 0] * [p_d; p_s; p_y; p_z]` equals
`-[r₁; r₂; r₃; r₄]`. -/
def IsAugmentedKKTSol {N nx nu m : ℕ}
    (W : Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ)
    (sigP : BlockFullVar N nx nu → ℝ)
    (sigS : Fin N × Fin m → ℝ)
    (G : Matrix (Fin N × Fin nx) (BlockFullVar N nx nu) ℝ)
    (H : Matrix (Fin N × Fin m) (BlockFullVar N nx nu) ℝ)
    (r1 : BlockFullVar N nx nu → ℝ)
    (r2 : Fin N × Fin m → ℝ)
    (r3 : Fin N × Fin nx → ℝ)
    (r4 : Fin N × Fin m → ℝ)
    (pd : BlockFullVar N nx nu → ℝ)
    (ps : Fin N × Fin m → ℝ)
    (py : Fin N × Fin nx → ℝ)
    (pz : Fin N × Fin m → ℝ) : Prop :=
  (W + Matrix.diagonal sigP) *ᵥ pd + Gᵀ *ᵥ py + Hᵀ *ᵥ pz = -r1 ∧
  Matrix.diagonal sigS *ᵥ ps + pz = -r2 ∧
  G *ᵥ pd = -r3 ∧
  H *ᵥ pd + ps = -r4

/-- Block index for a single scenario block `i` in the repaired arrowhead KKT system
`(Fin nx) ⊕ (Fin m) ⊕ (Fin nx) ⊕ (Fin m)` corresponding to
`(p_{x_i}, p_{s_i}, p_{y_i}, p_{z_i})`. -/
abbrev BlockArrowIdx (nx m : ℕ) : Type :=
  Fin nx ⊕ Fin m ⊕ Fin nx ⊕ Fin m

/-- Repaired diagonal block `A_i` of Eq. `\eqref{eq:kkt:arrowheadsystem}` for scenario `i`:
`[W_{x_i x_i} + Σ_{x_i}, 0, (G_x^i)ᵀ, (H_x^i)ᵀ; 0, Σ_{s_i}, 0, I; G_x^i, 0, 0, 0; H_x^i, I, 0, 0]`.
-/
def arrowheadDiagBlock {nx m : ℕ}
    (Wxx : Matrix (Fin nx) (Fin nx) ℝ) (sigX : Fin nx → ℝ) (sigS : Fin m → ℝ)
    (Gx : Matrix (Fin nx) (Fin nx) ℝ) (Hx : Matrix (Fin m) (Fin nx) ℝ) :
    Matrix (BlockArrowIdx nx m) (BlockArrowIdx nx m) ℝ :=
  Matrix.fromBlocks
    (Wxx + Matrix.diagonal sigX)
    (Matrix.fromCols 0 (Matrix.fromCols Gxᵀ Hxᵀ))
    (Matrix.fromRows 0 (Matrix.fromRows Gx Hx))
    (Matrix.fromBlocks (Matrix.diagonal sigS) (Matrix.fromCols 0 (1 : Matrix (Fin m) (Fin m) ℝ))
      (Matrix.fromRows 0 (1 : Matrix (Fin m) (Fin m) ℝ)) 0)

/-- Repaired linking block `B_i` of Eq. `\eqref{eq:kkt:arrowheadsystem}` (4 columns, including the
`0` column corresponding to `p_{s_i}`): `[W_{x_i u}ᵀ, 0, (G_u^i)ᵀ, (H_u^i)ᵀ]`. -/
def arrowheadLinkBlock {nx nu m : ℕ}
    (Wxu : Matrix (Fin nx) (Fin nu) ℝ) (Gu : Matrix (Fin nx) (Fin nu) ℝ)
    (Hu : Matrix (Fin m) (Fin nu) ℝ) :
    Matrix (Fin nu) (BlockArrowIdx nx m) ℝ :=
  Matrix.fromCols Wxuᵀ
    (Matrix.fromCols (0 : Matrix (Fin nu) (Fin m) ℝ) (Matrix.fromCols Guᵀ Huᵀ))

/-- Repaired arrowhead KKT system `\eqref{eq:kkt:arrowheadsystem}` using `A_0 = W_{uu} + Σ_u` and
4-column linking blocks `B_i = [W_{x_i u}ᵀ, 0, (G_u^i)ᵀ, (H_u^i)ᵀ]` (`W_{u x_i} = W_{x_i u}ᵀ`). -/
def IsArrowheadKKTSol {N nx nu m : ℕ}
    (Wxx : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (Wxu : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (Wuu : Matrix (Fin nu) (Fin nu) ℝ)
    (sigX : Fin N → Fin nx → ℝ)
    (sigU : Fin nu → ℝ)
    (sigS : Fin N → Fin m → ℝ)
    (Gx : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (Gu : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (Hx : Fin N → Matrix (Fin m) (Fin nx) ℝ)
    (Hu : Fin N → Matrix (Fin m) (Fin nu) ℝ)
    (rx : Fin N → Fin nx → ℝ)
    (ru : Fin nu → ℝ)
    (r2 : Fin N → Fin m → ℝ)
    (r3 : Fin N → Fin nx → ℝ)
    (r4 : Fin N → Fin m → ℝ)
    (px : Fin N → Fin nx → ℝ)
    (pu : Fin nu → ℝ)
    (ps : Fin N → Fin m → ℝ)
    (py : Fin N → Fin nx → ℝ)
    (pz : Fin N → Fin m → ℝ) : Prop :=
  (∀ i : Fin N,
    arrowheadDiagBlock (Wxx i) (sigX i) (sigS i) (Gx i) (Hx i) *ᵥ
        Sum.elim (px i) (Sum.elim (ps i) (Sum.elim (py i) (pz i))) +
      (arrowheadLinkBlock (Wxu i) (Gu i) (Hu i))ᵀ *ᵥ pu =
        -Sum.elim (rx i) (Sum.elim (r2 i) (Sum.elim (r3 i) (r4 i)))) ∧
  ((∑ i : Fin N,
      arrowheadLinkBlock (Wxu i) (Gu i) (Hu i) *ᵥ
        Sum.elim (px i) (Sum.elim (ps i) (Sum.elim (py i) (pz i)))) +
    (Wuu + Matrix.diagonal sigU) *ᵥ pu = -ru)

/-- Exact equivalence between the augmented KKT system `\eqref{eq:kkt:augmented}` (when `W`, `G`,
`H` have their block-angular structure with symmetric `W_{u x_i} = W_{x_i u}ᵀ`) and the repaired
arrowhead KKT system `IsArrowheadKKTSol`. -/
theorem isAugmentedKKTSol_iff_isArrowheadKKTSol {N nx nu m : ℕ}
    (W : Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ)
    (Wxx : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (Wxu : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (Wuu : Matrix (Fin nu) (Fin nu) ℝ)
    (hW_xx : ∀ i₁ i₂ j₁ j₂,
      W (Sum.inl (i₁, j₁)) (Sum.inl (i₂, j₂)) = if i₁ = i₂ then Wxx i₁ j₁ j₂ else 0)
    (hW_xu : ∀ i j k, W (Sum.inl (i, j)) (Sum.inr k) = Wxu i j k)
    (hW_ux : ∀ k i j, W (Sum.inr k) (Sum.inl (i, j)) = Wxu i j k)
    (hW_uu : ∀ k₁ k₂, W (Sum.inr k₁) (Sum.inr k₂) = Wuu k₁ k₂)
    (sigX : Fin N → Fin nx → ℝ) (sigU : Fin nu → ℝ) (sigS : Fin N → Fin m → ℝ)
    (G : Matrix (Fin N × Fin nx) (BlockFullVar N nx nu) ℝ)
    (Gx : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (Gu : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (hG_x : ∀ i₁ j₁ i₂ j₂,
      G (i₁, j₁) (Sum.inl (i₂, j₂)) = if i₂ = i₁ then Gx i₁ j₁ j₂ else 0)
    (hG_u : ∀ i j k, G (i, j) (Sum.inr k) = Gu i j k)
    (H : Matrix (Fin N × Fin m) (BlockFullVar N nx nu) ℝ)
    (Hx : Fin N → Matrix (Fin m) (Fin nx) ℝ) (Hu : Fin N → Matrix (Fin m) (Fin nu) ℝ)
    (hH_x : ∀ i₁ r i₂ j,
      H (i₁, r) (Sum.inl (i₂, j)) = if i₂ = i₁ then Hx i₁ r j else 0)
    (hH_u : ∀ i r k, H (i, r) (Sum.inr k) = Hu i r k)
    (rx : Fin N → Fin nx → ℝ) (ru : Fin nu → ℝ)
    (r2 : Fin N → Fin m → ℝ) (r3 : Fin N → Fin nx → ℝ) (r4 : Fin N → Fin m → ℝ)
    (px : Fin N → Fin nx → ℝ) (pu : Fin nu → ℝ)
    (ps : Fin N → Fin m → ℝ) (py : Fin N → Fin nx → ℝ) (pz : Fin N → Fin m → ℝ) :
    IsAugmentedKKTSol W (Sum.elim (Function.uncurry sigX) sigU) (Function.uncurry sigS)
        G H (Sum.elim (Function.uncurry rx) ru) (Function.uncurry r2)
        (Function.uncurry r3) (Function.uncurry r4)
        (packXU px pu) (Function.uncurry ps) (Function.uncurry py) (Function.uncurry pz) ↔
      IsArrowheadKKTSol Wxx Wxu Wuu sigX sigU sigS Gx Gu Hx Hu
        rx ru r2 r3 r4 px pu ps py pz := by
  have hr1_x : ∀ i j,
      ((W + Matrix.diagonal (Sum.elim (Function.uncurry sigX) sigU)) *ᵥ packXU px pu +
        Gᵀ *ᵥ Function.uncurry py + Hᵀ *ᵥ Function.uncurry pz) (Sum.inl (i, j)) =
      ((Wxx i + Matrix.diagonal (sigX i)) *ᵥ px i + (Gx i)ᵀ *ᵥ py i + (Hx i)ᵀ *ᵥ pz i +
        Wxu i *ᵥ pu) j := fun i j ↦ by
    simp only [Pi.add_apply, Matrix.add_mulVec, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.transpose_apply, hW_xx, hW_xu,
      hG_x, hH_x, Sum.elim_inl, Function.uncurry_apply_pair, packXU_inl, packXU_inr,
      Matrix.diagonal_apply]
    have hsW : (∑ i₂ : Fin N, ∑ j₂ : Fin nx,
        (if i = i₂ then Wxx i j j₂ else 0) * px i₂ j₂) =
        ∑ j₂ : Fin nx, Wxx i j j₂ * px i j₂ := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [hi'.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hsG : (∑ i₁ : Fin N, ∑ j₁ : Fin nx,
        (if i = i₁ then Gx i₁ j₁ j else 0) * py i₁ j₁) =
        ∑ j₁ : Fin nx, Gx i j₁ j * py i j₁ := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [hi'.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hsH : (∑ i₁ : Fin N, ∑ r : Fin m,
        (if i = i₁ then Hx i₁ r j else 0) * pz i₁ r) =
        ∑ r : Fin m, Hx i r j * pz i r := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [hi'.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hdiagX :
        (∑ x' : Fin N, ∑ j' : Fin nx,
            (if (Sum.inl (i, j) : BlockFullVar N nx nu) = Sum.inl (x', j') then
              sigX i j else 0) * px x' j') =
          ∑ j' : Fin nx, (if j = j' then sigX i j else 0) * px i j' := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [hi'.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hdiagU :
        (∑ x' : Fin nu,
            (if (Sum.inl (i, j) : BlockFullVar N nx nu) = Sum.inr x' then sigX i j else 0) *
              pu x') = 0 := by
      simp
    simp only [hsW, hsG, hsH, hdiagX, hdiagU]
    ring
  have hr1_u : ∀ k,
      ((W + Matrix.diagonal (Sum.elim (Function.uncurry sigX) sigU)) *ᵥ packXU px pu +
        Gᵀ *ᵥ Function.uncurry py + Hᵀ *ᵥ Function.uncurry pz) (Sum.inr k) =
      (∑ i : Fin N, ((Wxu i)ᵀ *ᵥ px i + (Gu i)ᵀ *ᵥ py i + (Hu i)ᵀ *ᵥ pz i) +
        (Wuu + Matrix.diagonal sigU) *ᵥ pu) k := fun k ↦ by
    simp only [Pi.add_apply, Matrix.add_mulVec, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.transpose_apply, hW_ux, hW_uu,
      hG_u, hH_u, Sum.elim_inr, packXU_inl, packXU_inr,
      Finset.sum_apply, Matrix.diagonal_apply, Function.uncurry_apply_pair]
    have hdiagX :
        (∑ x' : Fin N, ∑ j' : Fin nx,
            (if (Sum.inr k : BlockFullVar N nx nu) = Sum.inl (x', j') then sigU k else 0) *
              px x' j') = 0 := by simp
    have hdiagU :
        (∑ x' : Fin nu, (if (Sum.inr k : BlockFullVar N nx nu) = Sum.inr x' then sigU k else 0) *
            pu x') =
          ∑ x' : Fin nu, (if k = x' then sigU k else 0) * pu x' :=
      Finset.sum_congr rfl fun x' _ ↦ by simp
    simp only [hdiagX, hdiagU, Finset.sum_add_distrib]
    ring
  have hr2 : ∀ i r,
      (Matrix.diagonal (Function.uncurry sigS) *ᵥ Function.uncurry ps +
        Function.uncurry pz) (i, r) =
      (Matrix.diagonal (sigS i) *ᵥ ps i + pz i) r := fun i r ↦ by
    simp [Matrix.mulVec_diagonal]
  have hr3 : ∀ i j,
      (G *ᵥ packXU px pu) (i, j) = (Gx i *ᵥ px i + Gu i *ᵥ pu) j := fun i j ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      hG_x, hG_u, packXU_inl, packXU_inr, Pi.add_apply]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'; simp [hi']
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hr4 : ∀ i r,
      (H *ᵥ packXU px pu + Function.uncurry ps) (i, r) =
      (Hx i *ᵥ px i + ps i + Hu i *ᵥ pu) r := fun i r ↦ by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type, hH_x, hH_u, packXU_inl, packXU_inr, Function.uncurry_apply_pair]
    have hsH : (∑ i₂ : Fin N, ∑ j : Fin nx,
        (if i₂ = i then Hx i r j else 0) * px i₂ j) = ∑ j : Fin nx, Hx i r j * px i j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [hi']
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsH]; ring
  have har_block : ∀ i : Fin N,
      (arrowheadDiagBlock (Wxx i) (sigX i) (sigS i) (Gx i) (Hx i) *ᵥ
          Sum.elim (px i) (Sum.elim (ps i) (Sum.elim (py i) (pz i))) +
        (arrowheadLinkBlock (Wxu i) (Gu i) (Hu i))ᵀ *ᵥ pu =
          -Sum.elim (rx i) (Sum.elim (r2 i) (Sum.elim (r3 i) (r4 i)))) ↔
      ((Wxx i + Matrix.diagonal (sigX i)) *ᵥ px i + (Gx i)ᵀ *ᵥ py i + (Hx i)ᵀ *ᵥ pz i +
          Wxu i *ᵥ pu = -rx i ∧
        Matrix.diagonal (sigS i) *ᵥ ps i + pz i = -r2 i ∧
        Gx i *ᵥ px i + Gu i *ᵥ pu = -r3 i ∧
        Hx i *ᵥ px i + ps i + Hu i *ᵥ pu = -r4 i) := fun i ↦ by
    have hlhs :
        arrowheadDiagBlock (Wxx i) (sigX i) (sigS i) (Gx i) (Hx i) *ᵥ
            Sum.elim (px i) (Sum.elim (ps i) (Sum.elim (py i) (pz i))) +
          (arrowheadLinkBlock (Wxu i) (Gu i) (Hu i))ᵀ *ᵥ pu =
        Sum.elim
          ((Wxx i + Matrix.diagonal (sigX i)) *ᵥ px i + (Gx i)ᵀ *ᵥ py i + (Hx i)ᵀ *ᵥ pz i +
            Wxu i *ᵥ pu)
          (Sum.elim (Matrix.diagonal (sigS i) *ᵥ ps i + pz i)
            (Sum.elim (Gx i *ᵥ px i + Gu i *ᵥ pu) (Hx i *ᵥ px i + ps i + Hu i *ᵥ pu))) := by
      ext (j | r | j | r)
      · simp [arrowheadDiagBlock, arrowheadLinkBlock, Matrix.fromBlocks_mulVec,
          Matrix.fromCols_mulVec, Matrix.fromRows_mulVec, Matrix.transpose_fromCols,
          Matrix.transpose_transpose, add_assoc]
      · simp [arrowheadDiagBlock, arrowheadLinkBlock, Matrix.fromBlocks_mulVec,
          Matrix.fromCols_mulVec, Matrix.fromRows_mulVec, Matrix.transpose_fromCols,
          Matrix.transpose_transpose]
      · simp [arrowheadDiagBlock, arrowheadLinkBlock, Matrix.fromBlocks_mulVec,
          Matrix.fromCols_mulVec, Matrix.fromRows_mulVec, Matrix.transpose_fromCols,
          Matrix.transpose_transpose]
      · simp [arrowheadDiagBlock, arrowheadLinkBlock, Matrix.fromBlocks_mulVec,
          Matrix.fromCols_mulVec, Matrix.fromRows_mulVec, Matrix.transpose_fromCols,
          Matrix.transpose_transpose]
    rw [hlhs]
    constructor
    · intro h
      refine ⟨funext fun j ↦ congr_fun h (.inl j),
        funext fun r ↦ congr_fun h (.inr (.inl r)),
        funext fun j ↦ congr_fun h (.inr (.inr (.inl j))),
        funext fun r ↦ congr_fun h (.inr (.inr (.inr r)))⟩
    · rintro ⟨h1, h2, h3, h4⟩
      ext (j | r | j | r)
      · exact congr_fun h1 j
      · exact congr_fun h2 r
      · exact congr_fun h3 j
      · exact congr_fun h4 r
  have har_link :
      ((∑ i : Fin N,
          arrowheadLinkBlock (Wxu i) (Gu i) (Hu i) *ᵥ
            Sum.elim (px i) (Sum.elim (ps i) (Sum.elim (py i) (pz i)))) +
        (Wuu + Matrix.diagonal sigU) *ᵥ pu = -ru) ↔
      ((∑ i : Fin N, ((Wxu i)ᵀ *ᵥ px i + (Gu i)ᵀ *ᵥ py i + (Hu i)ᵀ *ᵥ pz i)) +
        (Wuu + Matrix.diagonal sigU) *ᵥ pu = -ru) := by
    have hsum : ∀ i : Fin N,
        arrowheadLinkBlock (Wxu i) (Gu i) (Hu i) *ᵥ
          Sum.elim (px i) (Sum.elim (ps i) (Sum.elim (py i) (pz i))) =
        (Wxu i)ᵀ *ᵥ px i + (Gu i)ᵀ *ᵥ py i + (Hu i)ᵀ *ᵥ pz i := fun i ↦ by
      simp [arrowheadLinkBlock, add_assoc]
    simp_rw [hsum]
  rw [IsAugmentedKKTSol, IsArrowheadKKTSol, har_link]
  simp_rw [har_block]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i ↦ ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · ext j; simpa [hr1_x i j] using congr_fun h1 (Sum.inl (i, j))
    · ext r; simpa [hr2 i r] using congr_fun h2 (i, r)
    · ext j; simpa [hr3 i j] using congr_fun h3 (i, j)
    · ext r; simpa [hr4 i r] using congr_fun h4 (i, r)
    · ext k; simpa [hr1_u k] using congr_fun h1 (Sum.inr k)
  · rintro ⟨hi, hu⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext (⟨i, j⟩ | k)
      · simpa [hr1_x i j] using congr_fun (hi i).1 j
      · simpa [hr1_u k] using congr_fun hu k
    · ext ⟨i, r⟩; simpa [hr2 i r] using congr_fun (hi i).2.1 r
    · ext ⟨i, j⟩; simpa [hr3 i j] using congr_fun (hi i).2.2.1 j
    · ext ⟨i, r⟩; simpa [hr4 i r] using congr_fun (hi i).2.2.2 r

/-- **Counterexample to `\eqref{eq:kkt:arrowheadsystem}` (`main.tex` lines 420–434)**:
even for a concrete `C^∞` `BlockNLP` instance on `N = 1, nx = 1, nu = 1, m = 1` with strictly
positive barrier scalings `Σ_x = 1, Σ_u = 1, Σ_s = 1`, invertible `G_x = 1`, and a valid solution
to the augmented system `\eqref{eq:kkt:augmented}`, the literal `A_0 = W_{uu}` equation of
`\eqref{eq:kkt:arrowheadsystem}` (omitting `Σ_u`) fails whenever `Σ_u *ᵥ p_u ≠ 0` (`p_u = 1`).
(Moreover, `B_i` in line 429 has only 3 block rows/columns rather than 4, omitting the slack
block.) -/
theorem exists_counterexample_paperArrowhead_ne_augmented :
    ∃ (P : BlockNLP 1 1 1 1)
      (x : Fin 1 → Fin 1 → ℝ) (u : Fin 1 → ℝ) (y : Fin 1 → Fin 1 → ℝ) (z : Fin 1 → Fin 1 → ℝ)
      (sigX : Fin 1 → Fin 1 → ℝ) (sigU : Fin 1 → ℝ) (sigS : Fin 1 → Fin 1 → ℝ)
      (rx : Fin 1 → Fin 1 → ℝ) (ru : Fin 1 → ℝ)
      (r2 : Fin 1 → Fin 1 → ℝ) (r3 : Fin 1 → Fin 1 → ℝ) (r4 : Fin 1 → Fin 1 → ℝ)
      (px : Fin 1 → Fin 1 → ℝ) (pu : Fin 1 → ℝ)
      (ps : Fin 1 → Fin 1 → ℝ) (py : Fin 1 → Fin 1 → ℝ) (pz : Fin 1 → Fin 1 → ℝ),
      (∀ i j, 0 < sigX i j) ∧ (∀ k, 0 < sigU k) ∧ (∀ i r, 0 < sigS i r) ∧
      IsUnit (P.blockEqJacX 0 (x 0) u) ∧
      IsAugmentedKKTSol
        (P.lagrangianHessian x u y z)
        (Sum.elim (Function.uncurry sigX) sigU) (Function.uncurry sigS)
        (P.eqJacobian x u) (P.ineqJacobian x u)
        (Sum.elim (Function.uncurry rx) ru) (Function.uncurry r2)
        (Function.uncurry r3) (Function.uncurry r4)
        (packXU px pu) (Function.uncurry ps) (Function.uncurry py) (Function.uncurry pz) ∧
      ¬ ((∑ i : Fin 1,
            ((P.blockHessXU i (x i) u (y i) (z i))ᵀ *ᵥ px i +
              (P.blockEqJacU i (x i) u)ᵀ *ᵥ py i +
              (P.blockIneqJacU i (x i) u)ᵀ *ᵥ pz i)) +
          (P.blockHessUUi 0 (x 0) u (y 0) (z 0)) *ᵥ pu = -ru) := by
  let P : BlockNLP 1 1 1 1 :=
    { obj := fun _ xu ↦ ((xu.1 0) ^ 2 + (xu.2 0) ^ 2) / 2
      eqCon := fun _ xu j ↦ xu.1 j
      ineqCon := fun _ xu _ ↦ xu.1 0 - 1
      contDiff_obj := fun _ ↦
        ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
            (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).contDiff.pow 2).add
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
            (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).contDiff.pow 2)).div_const 2
      contDiff_eqCon := fun _ ↦
        (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).contDiff
      contDiff_ineqCon := fun _ ↦
        contDiff_pi.mpr fun _ ↦
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
            (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).contDiff.sub contDiff_const }
  let x : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let u : Fin 1 → ℝ := fun _ ↦ 1
  let y : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let z : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let sigX : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let sigU : Fin 1 → ℝ := fun _ ↦ 1
  let sigS : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let px : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let pu : Fin 1 → ℝ := fun _ ↦ 1
  let ps : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let py : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let pz : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let rx : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let ru : Fin 1 → ℝ := fun _ ↦ -2
  let r2 : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let r3 : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let r4 : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  have hGx : P.blockEqJacX 0 (x 0) u = 1 := by
    ext j₁ j₂
    obtain rfl : j₁ = 0 := Fin.eq_zero j₁
    obtain rfl : j₂ = 0 := Fin.eq_zero j₂
    have hf : HasFDerivAt (P.eqCon 0)
        (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)) (x 0, u) :=
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).hasFDerivAt
    simp [BlockNLP.blockEqJacX_apply, P, hf.fderiv]
  have hLfd : ∀ xu : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      HasFDerivAt (P.blockLag 0 (y 0) (z 0))
        ((xu.1 0) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
            (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))) +
          (xu.2 0) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
            (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)))) xu := fun xu ↦ by
    let px0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
    let pu0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
    have hpx2 : HasFDerivAt (fun q ↦ px0 q * px0 q) ((2 * xu.1 0) • px0) xu := by
      refine (HasFDerivAt.mul px0.hasFDerivAt px0.hasFDerivAt).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro ⟨v1, v2⟩
      simp [px0]; ring
    have hpu2 : HasFDerivAt (fun q ↦ pu0 q * pu0 q) ((2 * xu.2 0) • pu0) xu := by
      refine (HasFDerivAt.mul pu0.hasFDerivAt pu0.hasFDerivAt).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro ⟨v1, v2⟩
      simp [pu0]; ring
    have hsum : HasFDerivAt (fun q ↦ (px0 q * px0 q + pu0 q * pu0 q) / 2)
        ((xu.1 0) • px0 + (xu.2 0) • pu0) xu := by
      have hdiv : HasFDerivAt (fun q ↦ (px0 q * px0 q + pu0 q * pu0 q) * (2 : ℝ)⁻¹)
          ((xu.1 0) • px0 + (xu.2 0) • pu0) xu := by
        refine ((hpx2.add hpu2).mul_const ((2 : ℝ)⁻¹)).congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro ⟨v1, v2⟩
        simp [px0, pu0]; ring
      simpa only [div_eq_mul_inv] using hdiv
    have hL_eq : P.blockLag 0 (y 0) (z 0) =
        fun q ↦ (px0 q * px0 q + pu0 q * pu0 q) / 2 := by
      ext q; simp [BlockNLP.blockLag_def, P, y, z, px0, pu0, sq]
    rw [hL_eq]; exact hsum
  have hL2 :
      fderiv ℝ (fderiv ℝ (P.blockLag 0 (y 0) (z 0))) (x 0, u) =
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
            (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).smulRight
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
            (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))) +
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
            (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).smulRight
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
            (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))) := by
    let px0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
    let pu0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
    have hfd : fderiv ℝ (P.blockLag 0 (y 0) (z 0)) =
        fun xu ↦ (xu.1 0) • px0 + (xu.2 0) • pu0 := funext fun xu ↦ (hLfd xu).fderiv
    rw [hfd]
    exact ((HasFDerivAt.smul_const px0.hasFDerivAt px0).add
      (HasFDerivAt.smul_const pu0.hasFDerivAt pu0)).fderiv
  have hW_uu : P.blockHessUUi 0 (x 0) u (y 0) (z 0) = 1 := by
    ext k₁ k₂
    obtain rfl : k₁ = 0 := Fin.eq_zero k₁
    obtain rfl : k₂ = 0 := Fin.eq_zero k₂
    simp [BlockNLP.blockHessUUi_apply, hL2]
  have hW_xu : P.blockHessXU 0 (x 0) u (y 0) (z 0) = 0 := by
    ext j k
    obtain rfl : j = 0 := Fin.eq_zero j
    obtain rfl : k = 0 := Fin.eq_zero k
    simp [BlockNLP.blockHessXU_apply, hL2]
  have hW_ux : P.blockHessUX 0 (x 0) u (y 0) (z 0) = 0 := by
    ext k j
    obtain rfl : k = 0 := Fin.eq_zero k
    obtain rfl : j = 0 := Fin.eq_zero j
    simp [BlockNLP.blockHessUX_apply, hL2]
  have hW_full : P.lagrangianHessian x u y z =
      Matrix.of fun a b : BlockFullVar 1 1 1 ↦ match a, b with
        | Sum.inl _, Sum.inl _ => 1
        | Sum.inr _, Sum.inr _ => 1
        | _, _ => 0 := by
    ext a b
    have hblk := P.lagrangianHessian_block x u y z
    rcases a with ⟨i₁, j₁⟩ | k₁ <;> rcases b with ⟨i₂, j₂⟩ | k₂
    · obtain rfl : i₁ = 0 := Fin.eq_zero i₁
      obtain rfl : i₂ = 0 := Fin.eq_zero i₂
      obtain rfl : j₁ = 0 := Fin.eq_zero j₁
      obtain rfl : j₂ = 0 := Fin.eq_zero j₂
      rw [hblk.1]; simp [BlockNLP.blockHessXX_apply, hL2]
    · obtain rfl : i₁ = 0 := Fin.eq_zero i₁
      obtain rfl : j₁ = 0 := Fin.eq_zero j₁
      obtain rfl : k₂ = 0 := Fin.eq_zero k₂
      rw [hblk.2.1 0 0 0, hW_xu]; rfl
    · obtain rfl : k₁ = 0 := Fin.eq_zero k₁
      obtain rfl : i₂ = 0 := Fin.eq_zero i₂
      obtain rfl : j₂ = 0 := Fin.eq_zero j₂
      rw [hblk.2.2.1 0 0 0, hW_ux]; rfl
    · obtain rfl : k₁ = 0 := Fin.eq_zero k₁
      obtain rfl : k₂ = 0 := Fin.eq_zero k₂
      rw [hblk.2.2.2, Fin.sum_univ_one, hW_uu]; rfl
  have hGu : P.blockEqJacU 0 (x 0) u = 0 := by
    ext j' k'
    have hf : HasFDerivAt (P.eqCon 0)
        (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)) (x 0, u) :=
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).hasFDerivAt
    simp [BlockNLP.blockEqJacU_apply, P, hf.fderiv]
  have hHu : P.blockIneqJacU 0 (x 0) u = 0 := by
    ext r' k'
    let px0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
    have hp0 : HasFDerivAt (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ q.1 0 - 1) px0 (x 0, u) :=
      px0.hasFDerivAt.sub_const _
    have hf : HasFDerivAt (P.ineqCon 0) (ContinuousLinearMap.pi fun _ : Fin 1 ↦ px0) (x 0, u) :=
      hasFDerivAt_pi.mpr fun _ ↦ hp0
    simp [BlockNLP.blockIneqJacU_apply, hf.fderiv, px0]
  have haug : IsAugmentedKKTSol
      (P.lagrangianHessian x u y z)
      (Sum.elim (Function.uncurry sigX) sigU) (Function.uncurry sigS)
      (P.eqJacobian x u) (P.ineqJacobian x u)
      (Sum.elim (Function.uncurry rx) ru) (Function.uncurry r2)
      (Function.uncurry r3) (Function.uncurry r4)
      (packXU px pu) (Function.uncurry ps) (Function.uncurry py) (Function.uncurry pz) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext (⟨i, j⟩ | k)
      · obtain rfl : i = 0 := Fin.eq_zero i
        obtain rfl : j = 0 := Fin.eq_zero j
        simp [px, pu, py, pz, rx, hW_full, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fintype.sum_prod_type]
      · obtain rfl : k = 0 := Fin.eq_zero k
        simp [px, pu, py, pz, ru, sigU, hW_full, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fintype.sum_prod_type]
        norm_num
    · ext ⟨i, r⟩
      obtain rfl : i = 0 := Fin.eq_zero i
      obtain rfl : r = 0 := Fin.eq_zero r
      simp [ps, pz, r2, Matrix.mulVec_diagonal]
    · ext ⟨i, j⟩
      obtain rfl : i = 0 := Fin.eq_zero i
      obtain rfl : j = 0 := Fin.eq_zero j
      have hGb := P.eqJacobian_block x u 0 0
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, hGb.1 0 0, hGb.2 0, hGu]
      simp [px, pu, r3]
    · ext ⟨i, r⟩
      obtain rfl : i = 0 := Fin.eq_zero i
      obtain rfl : r = 0 := Fin.eq_zero r
      have hHb := P.ineqJacobian_block x u 0 0
      rw [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, hHb.1 0 0, hHb.2 0, hHu]
      simp [px, pu, ps, r4]
  refine ⟨P, x, u, y, z, sigX, sigU, sigS, rx, ru, r2, r3, r4, px, pu, ps, py, pz,
    fun _ _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, ?_, haug, ?_⟩
  · rw [hGx]; exact isUnit_one
  · intro hwrong
    have h0 := congr_fun hwrong 0
    simp only [Fin.sum_univ_one, Pi.add_apply, Pi.neg_apply, hW_xu, hW_uu, hGu, hHu,
      px, py, pz, pu, ru, Matrix.zero_mulVec, Matrix.transpose_zero, Matrix.one_mulVec] at h0
    norm_num at h0

end AugmentedAndArrowhead

end Papers.arxiv_2301_04869

namespace Matrix

/-- Curtis–Powell–Reid column conflict graph for a sparsity pattern `S ⊆ m × n`: two distinct
columns are adjacent iff they share a row in `S`. -/
def colConflictGraph {m n : Type*} (S : Set (m × n)) : SimpleGraph n where
  Adj j₁ j₂ := j₁ ≠ j₂ ∧ ∃ i : m, (i, j₁) ∈ S ∧ (i, j₂) ∈ S
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ hi ↦ ⟨hi.2, hi.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Seed matrix induced by a coloring `C` of `colConflictGraph S`, with entry `(j, c)` equal to
`1` when `C j = c` and `0` otherwise. -/
def seedMatrix {m n ρ R : Type*} [Zero R] [One R] [DecidableEq ρ]
    {S : Set (m × n)} (C : (colConflictGraph S).Coloring ρ) : Matrix n ρ R :=
  Matrix.of fun j c ↦ if C j = c then 1 else 0

/-- Recover a matrix supported on `S` from its column-compressed product `B = A * seedMatrix C`. -/
def recoverColCompressed {m n ρ R : Type*} [Zero R] (S : Set (m × n))
    [DecidablePred (· ∈ S)] (C : (colConflictGraph S).Coloring ρ)
    (B : Matrix m ρ R) : Matrix m n R :=
  Matrix.of fun i j ↦ if (i, j) ∈ S then B i (C j) else 0

/-- A square sparsity pattern `S ⊆ n × n` is symmetric if `(i, j) ∈ S → (j, i) ∈ S`. -/
def IsSymmPattern {n : Type*} (S : Set (n × n)) : Prop :=
  ∀ ⦃i j : n⦄, (i, j) ∈ S → (j, i) ∈ S

/-- The support pattern of a symmetric matrix is symmetric. -/
theorem isSymmPattern_supportPattern_of_isSymm {n R : Type*} [Zero R]
    {A : Matrix n n R} (hA : A.IsSymm) : IsSymmPattern A.supportPattern := by
  intro i j hij
  rw [mem_supportPattern_iff] at hij ⊢
  rwa [show A j i = A i j from congrFun (congrFun hA i) j]

private lemma mul_seedMatrix_apply_of_mem {m n ρ R : Type*} [Fintype n] [Semiring R]
    [DecidableEq ρ] {S : Set (m × n)} {A : Matrix m n R} (hSub : A.supportPattern ⊆ S)
    (C : (colConflictGraph S).Coloring ρ) {i : m} {j : n} (hij : (i, j) ∈ S) :
    (A * seedMatrix (R := R) C) i (C j) = A i j := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single j]
  · simp [seedMatrix]
  · intro l hlj
    by_cases hA : A i l = 0
    · simp [hA]
    · have hil : (i, l) ∈ S := hSub (mem_supportPattern_iff.mpr hA)
      have hadj : (colConflictGraph S).Adj l j := ⟨hlj, i, hil, hij⟩
      have hne : C l ≠ C j := C.valid hadj
      simp [seedMatrix, hne]

/-- Exact Curtis–Powell–Reid column recovery: `recoverColCompressed S C (A * seedMatrix C) = A`
whenever `A.supportPattern ⊆ S`. -/
theorem recoverColCompressed_mul_seedMatrix_eq_self {m n ρ R : Type*} [Fintype n] [Semiring R]
    [DecidableEq ρ] (S : Set (m × n)) [DecidablePred (· ∈ S)]
    (C : (colConflictGraph S).Coloring ρ) {A : Matrix m n R} (hSub : A.supportPattern ⊆ S) :
    recoverColCompressed S C (A * seedMatrix (R := R) C) = A := by
  ext i j
  simp only [recoverColCompressed, Matrix.of_apply]
  split_ifs with hij
  · exact mul_seedMatrix_apply_of_mem hSub C hij
  · by_contra hne
    exact hij (hSub (mem_supportPattern_iff.mpr (Ne.symm hne)))

/-- Symmetric compressed entry recovery: for symmetric `A` with `A.supportPattern ⊆ S` and
`(a, b) ∈ S`, `A b a = (A * seedMatrix C) a (C b)`. -/
theorem symm_mul_seedMatrix_apply_of_supportPattern_subset {n ρ R : Type*} [Fintype n]
    [Semiring R] [DecidableEq ρ] {A : Matrix n n R} (hSymm : A.IsSymm)
    {S : Set (n × n)} (hSub : A.supportPattern ⊆ S)
    (C : (colConflictGraph S).Coloring ρ) {a b : n} (hab : (a, b) ∈ S) :
    A b a = (A * seedMatrix (R := R) C) a (C b) := by
  rw [mul_seedMatrix_apply_of_mem hSub C hab]
  exact congrFun (congrFun hSymm a) b

end Matrix

