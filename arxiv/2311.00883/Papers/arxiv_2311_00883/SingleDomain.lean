module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut-Gabriel Farcas, Rayomand P. Gundevia,
   Ramakanth Munipalli, Karen E. Willcox, "Domain decomposition for data-driven reduced modeling
   of large-scale systems", arXiv:2311.00883 (v2), https://arxiv.org/abs/2311.00883v2, DOI:
   https://doi.org/10.2514/1.J063715. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Single-Domain Physics-Based Operator Inference

This module formalizes the single-domain full-order simulation model and physics-based Operator
Inference (OpInf) reduced-order modeling framework from `arXiv:2311.00883v2` in Lean with standard
axioms: full-order nonlinear ODE trajectories and snapshot matrices; thin SVD existence, POD basis
truncation, captured Frobenius energy, and tail optimality; quadratic ROMs, Kronecker symmetry
redundancy, and unique `r(r + 1) / 2` symmetric operators; row-wise decoupled Tikhonov OpInf least
squares with closed-form normal-equation `∃!` minimizers; and a rank-`2` `4 × 4` witness.

## Main declarations

- `Papers.arxiv_2311_00883.stateIndexEquiv`, `Papers.arxiv_2311_00883.IsFomTrajectory`,
  `Papers.arxiv_2311_00883.snapshotCols`, `Papers.arxiv_2311_00883.snapshotDerivCols`.
- `Papers.arxiv_2311_00883.IsThinSVD`, `Papers.arxiv_2311_00883.exists_isThinSVD`,
  `Papers.arxiv_2311_00883.podBasis`, `Papers.arxiv_2311_00883.projectSnapshots`,
  `Papers.arxiv_2311_00883.frobenius_norm_sq_eq`.
- `Papers.arxiv_2311_00883.kronVec`, `Papers.arxiv_2311_00883.khatriRaoSelf`,
  `Papers.arxiv_2311_00883.quadRomField`, `Papers.arxiv_2311_00883.SymPair`,
  `Papers.arxiv_2311_00883.symQuadVec`, `Papers.arxiv_2311_00883.symQuadRomField`,
  `Papers.arxiv_2311_00883.compressQuadOp`, `Papers.arxiv_2311_00883.liftSymQuadOp`,
  `Papers.arxiv_2311_00883.mulVec_symQuadVec_eq_forall_iff`.
- `Papers.arxiv_2311_00883.sdOpInfObjective`, `Papers.arxiv_2311_00883.sdSymOpInfObjective`,
  `Papers.arxiv_2311_00883.sdRowSymOpInfObjective`,
  `Papers.arxiv_2311_00883.sdSymOpInfObjective_eq_sum_rows`,
  `Papers.arxiv_2311_00883.weighted_tikhonov_unique_min`,
  `Papers.arxiv_2311_00883.existsUnique_minimizer_sdSymOpInfObjective`,
  `Papers.arxiv_2311_00883.sdRowCoeffCount`,
  `Papers.arxiv_2311_00883.exists_injective_sdSymDesignMatrix_iff`,
  `Papers.arxiv_2311_00883.benchmarkSnapshots`.

## Source correspondence

- `\label{sec:background}`, `\label{eq:FOM_general}` (`DD_OpInf_final.tex`,
  lines 88–118): `stateIndexEquiv`, `IsFomTrajectory`, `snapshotCols`, `snapshotDerivCols`.
- `\label{subsec:SD_OpInf}`, `\label{eq:project_snapshots}` (`DD_OpInf_final.tex`, lines 124–135,
  147): `IsThinSVD`, `exists_isThinSVD`, `podBasis`, `projectSnapshots`,
  `IsThinSVD.frobenius_norm_projectSnapshots_sq`,
  `IsThinSVD.frobenius_norm_sub_podBasis_projectSnapshots_sq`. Line 129 writes "non-decreasing
  order $\sigma_1 \geq \sigma_2 \geq \ldots \geq \sigma_{n_t}$" in prose; the displayed
  inequalities specify nonincreasing order (`Antitone σ`).
- `\label{eq:ROM_quad_time_cont}` (`DD_OpInf_final.tex`, lines 137–141, 153–155, 161–163):
  `kronVec`, `khatriRaoSelf`, `quadRomField`, `shiftLeftSnapshots`, `shiftRightSnapshots`,
  `exists_ne_quadRomField_eq`, `SymPair`, `card_symPair`, `symQuadVec`, `symQuadRomField`,
  `compressQuadOp`, `liftSymQuadOp`, `mulVec_symQuadVec_eq_forall_iff`.
- `\label{eq:SD_OpInf_regularization_time_cont}` (`DD_OpInf_final.tex`, lines 142–166):
  `sdOpInfObjective`, `sdSymOpInfObjective`, `not_existsUnique_minimizer_sdOpInfObjective_zero`,
  `sdSymOpInfObjective_eq_sum_rows`, `minimizer_sdSymOpInfObjective_iff_forall_row`,
  `sdSymNormalSol`, `existsUnique_minimizer_sdSymOpInfObjective`,
  `existsUnique_minimizer_sdOpInfObjective`, `sdRowCoeffCount`,
  `exists_injective_sdSymDesignMatrix_iff`, `benchmarkSnapshots`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix ComplexOrder InnerProductSpace

namespace Papers.arxiv_2311_00883

/-! ### Full-order nonlinear ODE trajectories and snapshot matrices -/

/-- Equivalence indexing the `n = n_s * n_x` degrees of freedom of a discretized multi-variable
system with `n_s` physical state variables across `n_x` spatial grid points. -/
def stateIndexEquiv (n_s n_x : ℕ) : Fin n_s × Fin n_x ≃ Fin (n_s * n_x) := finProdFinEquiv

/-- Definitional formula for `stateIndexEquiv`. -/
theorem stateIndexEquiv_def (n_s n_x : ℕ) : stateIndexEquiv n_s n_x = finProdFinEquiv := rfl

/-- Coordinate value of `stateIndexEquiv` on `(s, x) : Fin n_s × Fin n_x`. -/
@[simp, grind =] theorem stateIndexEquiv_apply {n_s n_x : ℕ} (p : Fin n_s × Fin n_x) :
    (stateIndexEquiv n_s n_x p : ℕ) = p.2 + n_x * p.1 := rfl

/-- Total state dimension of `n_s` state variables across `n_x` spatial degrees of freedom. -/
theorem card_stateIndexEquiv_dom (n_s n_x : ℕ) :
    Fintype.card (Fin n_s × Fin n_x) = n_s * n_x := by
  rw [Fintype.card_congr (stateIndexEquiv n_s n_x), Fintype.card_fin]

/-- Predicate asserting that `q : ℝ → (Fin n → ℝ)` solves the `n`-dimensional nonlinear
initial-value problem `q(t_init) = q_init` and `q'(t) = f(t, q(t))` within `[t_init, t_final]`. -/
def IsFomTrajectory {n : ℕ} (t_init t_final : ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (q_init : Fin n → ℝ) (q : ℝ → (Fin n → ℝ)) : Prop :=
  q t_init = q_init ∧ ∀ t ∈ Set.Icc t_init t_final, ∀ a : Fin n,
    HasDerivWithinAt (fun τ ↦ q τ a) (f t (q t) a) (Set.Icc t_init t_final) t

/-- Definitional unfolding of `IsFomTrajectory`. -/
theorem isFomTrajectory_def {n : ℕ} (t_init t_final : ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (q_init : Fin n → ℝ) (q : ℝ → (Fin n → ℝ)) :
    IsFomTrajectory t_init t_final f q_init q ↔
      q t_init = q_init ∧ ∀ t ∈ Set.Icc t_init t_final, ∀ a : Fin n,
        HasDerivWithinAt (fun τ ↦ q τ a) (f t (q t) a) (Set.Icc t_init t_final) t := Iff.rfl

/-- Simplification characterization of `IsFomTrajectory`. -/
@[simp, grind =] theorem isFomTrajectory_iff {n : ℕ} {t_init t_final : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {q_init : Fin n → ℝ} {q : ℝ → (Fin n → ℝ)} :
    IsFomTrajectory t_init t_final f q_init q ↔
      q t_init = q_init ∧ ∀ t ∈ Set.Icc t_init t_final, ∀ a : Fin n,
        HasDerivWithinAt (fun τ ↦ q τ a) (f t (q t) a) (Set.Icc t_init t_final) t := Iff.rfl

/-- Initial-condition projection from `IsFomTrajectory`. -/
theorem IsFomTrajectory.init_eq {n : ℕ} {t_init t_final : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {q_init : Fin n → ℝ} {q : ℝ → (Fin n → ℝ)}
    (hq : IsFomTrajectory t_init t_final f q_init q) : q t_init = q_init := hq.1

/-- Pointwise component derivative along an `IsFomTrajectory`. -/
theorem IsFomTrajectory.hasDerivWithinAt {n : ℕ} {t_init t_final : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {q_init : Fin n → ℝ} {q : ℝ → (Fin n → ℝ)}
    (hq : IsFomTrajectory t_init t_final f q_init q)
    {t : ℝ} (ht : t ∈ Set.Icc t_init t_final) (a : Fin n) :
    HasDerivWithinAt (fun τ ↦ q τ a) (f t (q t) a) (Set.Icc t_init t_final) t := hq.2 t ht a

/-- Snapshot matrix `Q ∈ ℝ^{n × n_t}` whose `m`-th column records `q (times m)`. -/
def snapshotCols {n n_t : ℕ} (q : ℝ → (Fin n → ℝ)) (times : Fin n_t → ℝ) :
    Matrix (Fin n) (Fin n_t) ℝ := fun a m ↦ q (times m) a

/-- Definitional formula for `snapshotCols`. -/
theorem snapshotCols_def {n n_t : ℕ} (q : ℝ → (Fin n → ℝ)) (times : Fin n_t → ℝ) :
    snapshotCols q times = fun a m ↦ q (times m) a := rfl

/-- Entrywise evaluation of `snapshotCols`. -/
@[simp, grind =] theorem snapshotCols_apply {n n_t : ℕ} (q : ℝ → (Fin n → ℝ)) (times : Fin n_t → ℝ)
    (a : Fin n) (m : Fin n_t) : snapshotCols q times a m = q (times m) a := rfl

/-- Time-derivative snapshot matrix `Q_dot ∈ ℝ^{n × n_t}` evaluating `f (times m) (q (times m))`. -/
def snapshotDerivCols {n n_t : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (q : ℝ → (Fin n → ℝ)) (times : Fin n_t → ℝ) :
    Matrix (Fin n) (Fin n_t) ℝ := fun a m ↦ f (times m) (q (times m)) a

/-- Definitional formula for `snapshotDerivCols`. -/
theorem snapshotDerivCols_def {n n_t : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (q : ℝ → (Fin n → ℝ)) (times : Fin n_t → ℝ) :
    snapshotDerivCols f q times = fun a m ↦ f (times m) (q (times m)) a := rfl

/-- Entrywise evaluation of `snapshotDerivCols`. -/
@[simp, grind =] theorem snapshotDerivCols_apply {n n_t : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (q : ℝ → (Fin n → ℝ)) (times : Fin n_t → ℝ) (a : Fin n) (m : Fin n_t) :
    snapshotDerivCols f q times a m = f (times m) (q (times m)) a := rfl

/-- Along an `IsFomTrajectory` sampled at `times m ∈ [t_init, t_final]`, each state component
`τ ↦ q τ a` has derivative `snapshotDerivCols f q times a m` at `times m`. -/
theorem IsFomTrajectory.hasDerivWithinAt_snapshotDerivCols {n n_t : ℕ}
    {t_init t_final : ℝ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {q_init : Fin n → ℝ} {q : ℝ → (Fin n → ℝ)} (hq : IsFomTrajectory t_init t_final f q_init q)
    {times : Fin n_t → ℝ} (htimes : ∀ m, times m ∈ Set.Icc t_init t_final)
    (m : Fin n_t) (a : Fin n) :
    HasDerivWithinAt (fun τ ↦ q τ a) (snapshotDerivCols f q times a m)
      (Set.Icc t_init t_final) (times m) := hq.2 (times m) (htimes m) a

/-- Training sub-horizon restriction (`t_train ≤ t_final`) for `snapshotDerivCols`. -/
theorem IsFomTrajectory.hasDerivWithinAt_snapshotDerivCols_of_le {n n_t : ℕ}
    {t_init t_train t_final : ℝ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {q_init : Fin n → ℝ} {q : ℝ → (Fin n → ℝ)}
    (hq : IsFomTrajectory t_init t_final f q_init q) (htrain : t_train ≤ t_final)
    {times : Fin n_t → ℝ} (htimes : ∀ m, times m ∈ Set.Icc t_init t_train)
    (m : Fin n_t) (a : Fin n) :
    HasDerivWithinAt (fun τ ↦ q τ a) (snapshotDerivCols f q times a m)
      (Set.Icc t_init t_train) (times m) :=
  (hq.2 (times m) (Set.Icc_subset_Icc_right htrain (htimes m)) a).mono
    (Set.Icc_subset_Icc_right htrain)

/-! ### Thin SVD, POD basis truncation, and low-dimensional snapshot projection -/

private lemma real_conjTranspose {ι κ : Type*} (M : Matrix ι κ ℝ) : Mᴴ = Mᵀ := by ext; simp

/-- Predicate asserting that `(V, σ, W)` is a thin singular value decomposition of
`Q ∈ ℝ^{n × n_t}`: `Vᵀ * V = 1`, `Wᵀ * W = 1`, `0 ≤ σ`, `Antitone σ`, and
`Q = V * Matrix.diagonal σ * Wᵀ`. -/
def IsThinSVD {n n_t : ℕ} (Q : Matrix (Fin n) (Fin n_t) ℝ)
    (V : Matrix (Fin n) (Fin n_t) ℝ) (σ : Fin n_t → ℝ) (W : Matrix (Fin n_t) (Fin n_t) ℝ) : Prop :=
  Vᵀ * V = 1 ∧ Wᵀ * W = 1 ∧ (∀ j, 0 ≤ σ j) ∧ Antitone σ ∧ Q = V * Matrix.diagonal σ * Wᵀ

/-- Definitional unfolding of `IsThinSVD`. -/
theorem isThinSVD_def {n n_t : ℕ} (Q : Matrix (Fin n) (Fin n_t) ℝ)
    (V : Matrix (Fin n) (Fin n_t) ℝ) (σ : Fin n_t → ℝ) (W : Matrix (Fin n_t) (Fin n_t) ℝ) :
    IsThinSVD Q V σ W ↔
      Vᵀ * V = 1 ∧ Wᵀ * W = 1 ∧ (∀ j, 0 ≤ σ j) ∧ Antitone σ ∧ Q = V * Matrix.diagonal σ * Wᵀ :=
  Iff.rfl

/-- Simplification characterization of `IsThinSVD`. -/
@[simp, grind =] theorem isThinSVD_iff {n n_t : ℕ} {Q : Matrix (Fin n) (Fin n_t) ℝ}
    {V : Matrix (Fin n) (Fin n_t) ℝ} {σ : Fin n_t → ℝ} {W : Matrix (Fin n_t) (Fin n_t) ℝ} :
    IsThinSVD Q V σ W ↔
      Vᵀ * V = 1 ∧ Wᵀ * W = 1 ∧ (∀ j, 0 ≤ σ j) ∧ Antitone σ ∧ Q = V * Matrix.diagonal σ * Wᵀ :=
  Iff.rfl

/-- Right-orthogonality `W * Wᵀ = 1` of the square right singular factor in `IsThinSVD`. -/
theorem IsThinSVD.mul_transpose_right {n n_t : ℕ} {Q : Matrix (Fin n) (Fin n_t) ℝ}
    {V : Matrix (Fin n) (Fin n_t) ℝ} {σ : Fin n_t → ℝ} {W : Matrix (Fin n_t) (Fin n_t) ℝ}
    (h : IsThinSVD Q V σ W) : W * Wᵀ = 1 := mul_eq_one_comm.mp h.2.1

/-- Existence of a thin SVD implies `n_t ≤ n` via column orthonormality `Vᵀ * V = 1`. -/
theorem IsThinSVD.le_rows {n n_t : ℕ} {Q : Matrix (Fin n) (Fin n_t) ℝ}
    {V : Matrix (Fin n) (Fin n_t) ℝ} {σ : Fin n_t → ℝ} {W : Matrix (Fin n_t) (Fin n_t) ℝ}
    (h : IsThinSVD Q V σ W) : n_t ≤ n := by
  have hinj : Function.Injective V.mulVecLin := fun x y hxy ↦ by
    have hmul : (Vᵀ * V).mulVecLin x = (Vᵀ * V).mulVecLin y := by
      simpa [Matrix.mulVec_mulVec] using congrArg Vᵀ.mulVecLin hxy
    simpa [h.1] using hmul
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- In any thin SVD `(V, σ, W)` of `Q`, `σ j = (Matrix.toEuclideanLin Q).singularValues j`. -/
theorem IsThinSVD.singularValues_eq {n n_t : ℕ} {Q : Matrix (Fin n) (Fin n_t) ℝ}
    {V : Matrix (Fin n) (Fin n_t) ℝ} {σ : Fin n_t → ℝ} {W : Matrix (Fin n_t) (Fin n_t) ℝ}
    (h : IsThinSVD Q V σ W) (j : Fin n_t) :
    σ j = (Matrix.toEuclideanLin Q).singularValues j := by
  rcases h with ⟨hV, hW, hσ_nn, hσ_anti, hQ⟩
  let A := Matrix.toEuclideanLin Q
  have hgram : Qᵀ * Q = W * Matrix.diagonal (fun k ↦ σ k ^ 2) * Wᵀ := by
    rw [hQ]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal σ),
      Matrix.diagonal_mul_diagonal]
    simp only [sq, ← Matrix.mul_assoc]
  have hWu : W ∈ Matrix.unitaryGroup (Fin n_t) ℝ :=
    Matrix.mem_unitaryGroup_iff'.mpr (by simpa [Matrix.star_eq_conjTranspose, real_conjTranspose])
  let e := (EuclideanSpace.basisFun (Fin n_t) ℝ).map
    (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨W, hWu⟩)
  have heig : ∀ k : Fin n_t,
      (LinearMap.adjoint A ∘ₗ A) (e k) = ((σ k ^ 2 : ℝ) : ℝ) • e k := fun k ↦ by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, real_conjTranspose]
    have hcomp : Matrix.toEuclideanLin Qᵀ (A (e k)) = Matrix.toEuclideanLin (Qᵀ * Q) (e k) := by
      simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [LinearMap.comp_apply, hcomp, hgram]
    have hek : e k = WithLp.toLp 2 (W.col k) := by simp [e, EuclideanSpace.basisFun_apply]
    have hWk : Wᵀ *ᵥ W.col k = Pi.single k 1 := by
      ext r
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
        eq_comm] using congrArg (fun M ↦ M r k) hW
    ext m
    simp only [hek, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hWk]
    simp [Matrix.mulVec_single, mul_comm]
  have hsq : A.singularValues j ^ 2 = σ j ^ 2 :=
    A.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e
      (fun a b hab ↦ pow_le_pow_left₀ (hσ_nn b) (hσ_anti hab) 2) heig j
  exact ((sq_eq_sq₀ (A.singularValues_nonneg j) (hσ_nn j)).mp hsq).symm

/-- **Unconditional Thin SVD Existence Theorem.** Every snapshot matrix `Q ∈ ℝ^{n × n_t}` with
`n_t ≤ n` admits a thin SVD `(V, σ, W)` whose diagonal entries equal the ordered singular values
of `Q`. -/
theorem exists_isThinSVD {n n_t : ℕ} (Q : Matrix (Fin n) (Fin n_t) ℝ) (hn : n_t ≤ n) :
    ∃ (V : Matrix (Fin n) (Fin n_t) ℝ) (σ : Fin n_t → ℝ) (W : Matrix (Fin n_t) (Fin n_t) ℝ),
      IsThinSVD Q V σ W ∧
        ∀ j : Fin n_t, σ j = (Matrix.toEuclideanLin Q).singularValues j := by
  let A := Matrix.toEuclideanLin Q
  obtain ⟨v, w, hv, hw, hA⟩ := A.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  have hp : n_t = min (Module.finrank ℝ (EuclideanSpace ℝ (Fin n_t)))
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := by simp [hn]
  let idx := finCongr hp
  let V : Matrix (Fin n) (Fin n_t) ℝ := Matrix.of fun a j ↦ (w (idx j)) a
  let σ : Fin n_t → ℝ := fun j ↦ A.singularValues j
  let W : Matrix (Fin n_t) (Fin n_t) ℝ := Matrix.of fun m j ↦ (v (idx j)) m
  have hV : Vᵀ * V = 1 := by
    ext i j
    simpa [V, Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply, mul_comm,
      idx.injective.eq_iff] using orthonormal_iff_ite.mp hw (idx i) (idx j)
  have hW : Wᵀ * W = 1 := by
    ext i j
    simpa [W, Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply, mul_comm,
      idx.injective.eq_iff] using orthonormal_iff_ite.mp hv (idx i) (idx j)
  have hQ : Q = V * Matrix.diagonal σ * Wᵀ := by
    ext a m
    have hAm := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u a)
      (LinearMap.congr_fun hA (EuclideanSpace.single m 1))
    have hQa : A (EuclideanSpace.single m 1) a = Q a m := by
      simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single]
    rw [hQa] at hAm; rw [hAm]
    simp only [LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, WithLp.ofLp_sum,
      WithLp.ofLp_smul, smul_eq_mul]
    rw [← idx.sum_comp]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner : ⟪v (idx j), EuclideanSpace.single m (1 : ℝ)⟫_ℝ = (v (idx j)) m := by
      simp [EuclideanSpace.inner_single_right]
    rw [hinner]; dsimp [V, W, σ, idx]; ring
  exact ⟨V, σ, W, ⟨hV, hW, fun j ↦ A.singularValues_nonneg j,
    fun _ _ hij ↦ A.singularValues_antitone hij, hQ⟩, fun _ ↦ rfl⟩

/-- Truncated `r`-column POD basis `V_r ∈ ℝ^{n × r}` extracted from the first `r` columns of `V`. -/
def podBasis {n n_t r : ℕ} (V : Matrix (Fin n) (Fin n_t) ℝ) (hr : r ≤ n_t) :
    Matrix (Fin n) (Fin r) ℝ := fun a j ↦ V a (Fin.castLE hr j)

/-- Definitional formula for `podBasis`. -/
theorem podBasis_def {n n_t r : ℕ} (V : Matrix (Fin n) (Fin n_t) ℝ) (hr : r ≤ n_t) :
    podBasis V hr = fun a j ↦ V a (Fin.castLE hr j) := rfl

/-- Entrywise evaluation of `podBasis`. -/
@[simp, grind =] theorem podBasis_apply {n n_t r : ℕ} (V : Matrix (Fin n) (Fin n_t) ℝ)
    (hr : r ≤ n_t) (a : Fin n) (j : Fin r) : podBasis V hr a j = V a (Fin.castLE hr j) := rfl

/-- Column orthonormality `(podBasis V hr)ᵀ * podBasis V hr = 1` from `Vᵀ * V = 1`. -/
theorem transpose_podBasis_mul_self {n n_t r : ℕ} {V : Matrix (Fin n) (Fin n_t) ℝ}
    (hV : Vᵀ * V = 1) (hr : r ≤ n_t) : (podBasis V hr)ᵀ * podBasis V hr = 1 := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply, (Fin.castLE_injective hr).eq_iff] using
    congrArg (fun M ↦ M (Fin.castLE hr i) (Fin.castLE hr j)) hV

/-- Reduced snapshot representation `Q_hat = V_rᵀ * Q ∈ ℝ^{r × n_t}`. -/
def projectSnapshots {n r n_t : ℕ} (V_r : Matrix (Fin n) (Fin r) ℝ)
    (Q : Matrix (Fin n) (Fin n_t) ℝ) : Matrix (Fin r) (Fin n_t) ℝ := V_rᵀ * Q

/-- Definitional formula for `projectSnapshots`. -/
theorem projectSnapshots_def {n r n_t : ℕ} (V_r : Matrix (Fin n) (Fin r) ℝ)
    (Q : Matrix (Fin n) (Fin n_t) ℝ) : projectSnapshots V_r Q = V_rᵀ * Q := rfl

/-- Entrywise inner-product formula for `projectSnapshots`. -/
@[simp, grind =] theorem projectSnapshots_apply {n r n_t : ℕ} (V_r : Matrix (Fin n) (Fin r) ℝ)
    (Q : Matrix (Fin n) (Fin n_t) ℝ) (j : Fin r) (m : Fin n_t) :
    projectSnapshots V_r Q j m = ∑ a : Fin n, V_r a j * Q a m := by
  simp [projectSnapshots, Matrix.mul_apply]

/-- Linear projection by `V_rᵀ` commutes with `HasDerivWithinAt` on `q : ℝ → Fin n → ℝ`. -/
theorem hasDerivWithinAt_mulVec_transpose {n r : ℕ} (V_r : Matrix (Fin n) (Fin r) ℝ)
    {q : ℝ → (Fin n → ℝ)} {q' : Fin n → ℝ} {s : Set ℝ} {t : ℝ}
    (hq : ∀ a : Fin n, HasDerivWithinAt (fun τ ↦ q τ a) (q' a) s t) (j : Fin r) :
    HasDerivWithinAt (fun τ ↦ (V_rᵀ *ᵥ q τ) j) ((V_rᵀ *ᵥ q') j) s t := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact HasDerivWithinAt.fun_sum fun a _ ↦ (hq a).const_mul (V_r a j)

/-- Along an `IsFomTrajectory` sampled at `times m ∈ [t_init, t_final]`, `τ ↦ V_rᵀ *ᵥ q τ` has time
derivative `projectSnapshots V_r (snapshotDerivCols f q times) j m` at `times m`. -/
theorem IsFomTrajectory.hasDerivWithinAt_projectSnapshots {n r n_t : ℕ}
    {t_init t_final : ℝ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {q_init : Fin n → ℝ} {q : ℝ → (Fin n → ℝ)}
    (hq : IsFomTrajectory t_init t_final f q_init q) (V_r : Matrix (Fin n) (Fin r) ℝ)
    {times : Fin n_t → ℝ} (htimes : ∀ m, times m ∈ Set.Icc t_init t_final)
    (m : Fin n_t) (j : Fin r) :
    HasDerivWithinAt (fun τ ↦ (V_rᵀ *ᵥ q τ) j)
      (projectSnapshots V_r (snapshotDerivCols f q times) j m)
      (Set.Icc t_init t_final) (times m) := by
  simpa [Matrix.mulVec, dotProduct] using
    hasDerivWithinAt_mulVec_transpose V_r (fun a ↦ hq.2 (times m) (htimes m) a) j

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm of `M : Matrix ι κ ℝ` equals the sum of its squared entries. -/
theorem frobenius_norm_sq_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    ‖M‖ ^ 2 = ∑ i : ι, ∑ j : κ, (M i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsum : ∑ i : ι, ∑ j : κ, ‖M i j‖ ^ (2 : ℝ) = ∑ i : ι, ∑ j : κ, (M i j) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hsum]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_mul_diagonal_mul_transpose {n n_t : ℕ}
    {V : Matrix (Fin n) (Fin n_t) ℝ} {W : Matrix (Fin n_t) (Fin n_t) ℝ}
    (hV : Vᵀ * V = 1) (hW : Wᵀ * W = 1) (d : Fin n_t → ℝ) :
    ‖V * Matrix.diagonal d * Wᵀ‖ ^ 2 = ∑ j : Fin n_t, (d j) ^ 2 := by
  set M := V * Matrix.diagonal d * Wᵀ
  have htr : ‖M‖ ^ 2 = (Mᵀ * M).trace := by
    rw [frobenius_norm_sq_eq, Finset.sum_comm]; simp [Matrix.trace, Matrix.mul_apply, sq]
  have hM : Mᵀ * M = W * Matrix.diagonal (fun j ↦ (d j) ^ 2) * Wᵀ := by
    simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal d),
      Matrix.diagonal_mul_diagonal]
    simp only [sq, ← Matrix.mul_assoc]
  rw [htr, hM, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  simp [Matrix.trace]

/-- Under `IsThinSVD Q V σ W`, `(projectSnapshots (podBasis V hr) Q) j m = σ j * W m j`. -/
theorem IsThinSVD.projectSnapshots_podBasis_apply {n n_t r : ℕ}
    {Q : Matrix (Fin n) (Fin n_t) ℝ} {V : Matrix (Fin n) (Fin n_t) ℝ}
    {σ : Fin n_t → ℝ} {W : Matrix (Fin n_t) (Fin n_t) ℝ}
    (h : IsThinSVD Q V σ W) (hr : r ≤ n_t) (j : Fin r) (m : Fin n_t) :
    projectSnapshots (podBasis V hr) Q j m = σ (Fin.castLE hr j) * W m (Fin.castLE hr j) := by
  have hVtV : (podBasis V hr)ᵀ * V =
      Matrix.of (fun i k ↦ if Fin.castLE hr i = k then (1 : ℝ) else 0) := by
    ext i k; simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun M ↦ M (Fin.castLE hr i) k) h.1
  have hprod : projectSnapshots (podBasis V hr) Q =
      ((podBasis V hr)ᵀ * V) * (Matrix.diagonal σ * Wᵀ) := by
    rw [projectSnapshots_def, h.2.2.2.2]; simp only [Matrix.mul_assoc]
  simpa [hVtV, Matrix.mul_apply, Matrix.diagonal_apply] using congrArg (fun M ↦ M j m) hprod

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm of `Q` under `IsThinSVD Q V σ W`: `‖Q‖_F^2 = ∑ j, σ_j^2`. -/
theorem IsThinSVD.frobenius_norm_sq_eq {n n_t : ℕ}
    {Q : Matrix (Fin n) (Fin n_t) ℝ} {V : Matrix (Fin n) (Fin n_t) ℝ}
    {σ : Fin n_t → ℝ} {W : Matrix (Fin n_t) (Fin n_t) ℝ} (h : IsThinSVD Q V σ W) :
    ‖Q‖ ^ 2 = ∑ j : Fin n_t, (σ j) ^ 2 := by
  rw [h.2.2.2.2]; exact frobenius_norm_sq_mul_diagonal_mul_transpose h.1 h.2.1 σ

open scoped Matrix.Norms.Frobenius in
/-- **Captured POD Frobenius energy:** squared Frobenius norm equals `∑_{j < r} σ_j^2`. -/
theorem IsThinSVD.frobenius_norm_projectSnapshots_sq {n n_t r : ℕ}
    {Q : Matrix (Fin n) (Fin n_t) ℝ} {V : Matrix (Fin n) (Fin n_t) ℝ}
    {σ : Fin n_t → ℝ} {W : Matrix (Fin n_t) (Fin n_t) ℝ}
    (h : IsThinSVD Q V σ W) (hr : r ≤ n_t) :
    ‖projectSnapshots (podBasis V hr) Q‖ ^ 2 = ∑ j : Fin r, (σ (Fin.castLE hr j)) ^ 2 := by
  rw [Papers.arxiv_2311_00883.frobenius_norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hw : ∑ m : Fin n_t, W m (Fin.castLE hr j) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, sq] using
      congrArg (fun M ↦ M (Fin.castLE hr j) (Fin.castLE hr j)) h.2.1
  calc ∑ m : Fin n_t, (projectSnapshots (podBasis V hr) Q j m) ^ 2
      = ∑ m : Fin n_t, (σ (Fin.castLE hr j)) ^ 2 * W m (Fin.castLE hr j) ^ 2 :=
        Finset.sum_congr rfl fun m _ ↦ by rw [h.projectSnapshots_podBasis_apply hr j m, mul_pow]
    _ = (σ (Fin.castLE hr j)) ^ 2 * ∑ m : Fin n_t, W m (Fin.castLE hr j) ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (σ (Fin.castLE hr j)) ^ 2 := by rw [hw, mul_one]

open scoped Matrix.Norms.Frobenius in
/-- **POD tail reconstruction error:** squared Frobenius error equals `∑_{j ≥ r} σ_j^2`. -/
theorem IsThinSVD.frobenius_norm_sub_podBasis_projectSnapshots_sq {n n_t r : ℕ}
    {Q : Matrix (Fin n) (Fin n_t) ℝ} {V : Matrix (Fin n) (Fin n_t) ℝ}
    {σ : Fin n_t → ℝ} {W : Matrix (Fin n_t) (Fin n_t) ℝ}
    (h : IsThinSVD Q V σ W) (hr : r ≤ n_t) :
    ‖Q - podBasis V hr * projectSnapshots (podBasis V hr) Q‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n_t ↦ r ≤ (j : ℕ)), (σ j) ^ 2 := by
  let σ_tr : Fin n_t → ℝ := fun k ↦ if (k : ℕ) < r then σ k else 0
  have hrec : podBasis V hr * projectSnapshots (podBasis V hr) Q =
      V * Matrix.diagonal σ_tr * Wᵀ := by
    ext a m
    simp only [Matrix.mul_apply, podBasis_apply, h.projectSnapshots_podBasis_apply hr,
      Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    symm
    have hsplit : ∀ k : Fin n_t, V a k * σ_tr k * W m k =
        if (k : ℕ) < r then V a k * (σ k * W m k) else 0 := fun k ↦ by
      dsimp [σ_tr]; split_ifs <;> ring
    simp_rw [hsplit, ← Finset.sum_filter]
    refine Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) heq))
      (fun j _ ↦ ⟨Fin.castLE hr j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, by ext; rfl⟩)
      fun k hk ↦ ?_
    have hcast : Fin.castLE hr ⟨k.1, (Finset.mem_filter.mp hk).2⟩ = k := by ext; rfl
    rw [hcast]
  have hd : Matrix.diagonal σ - Matrix.diagonal σ_tr =
      Matrix.diagonal (fun k : Fin n_t ↦ if r ≤ (k : ℕ) then σ k else 0) := by
    ext i j; rcases eq_or_ne i j with rfl | hij
    · by_cases hlt : (i : ℕ) < r
      · simp [σ_tr, hlt, not_le_of_gt hlt]
      · simp [σ_tr, hlt, not_lt.mp hlt]
    · simp [hij]
  have hdiff : Q - podBasis V hr * projectSnapshots (podBasis V hr) Q =
      V * Matrix.diagonal (fun k : Fin n_t ↦ if r ≤ (k : ℕ) then σ k else 0) * Wᵀ := by
    rw [hrec]
    conv_lhs => enter [1]; rw [h.2.2.2.2]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hd]
  rw [hdiff, frobenius_norm_sq_mul_diagonal_mul_transpose h.1 h.2.1, Finset.sum_filter]
  exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp

open scoped Matrix.Norms.Frobenius in
/-- **Mirsky–Eckart–Young optimality of POD projection.** Under `IsThinSVD Q V σ W` and
`hr : r ≤ n_t`, `podBasis V hr * projectSnapshots (podBasis V hr) Q` minimizes `‖Q - B‖_F` over all
`B` of rank at most `r`. -/
theorem IsThinSVD.frobenius_norm_sub_podBasis_le_of_rank_le {n n_t r : ℕ}
    {Q : Matrix (Fin n) (Fin n_t) ℝ} {V : Matrix (Fin n) (Fin n_t) ℝ}
    {σ : Fin n_t → ℝ} {W : Matrix (Fin n_t) (Fin n_t) ℝ}
    (h : IsThinSVD Q V σ W) (hr : r ≤ n_t) {B : Matrix (Fin n) (Fin n_t) ℝ} (hB : B.rank ≤ r) :
    ‖Q - podBasis V hr * projectSnapshots (podBasis V hr) Q‖ ≤ ‖Q - B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [h.frobenius_norm_sub_podBasis_projectSnapshots_sq hr]
  have hmin : min (Fintype.card (Fin n_t)) (Fintype.card (Fin n)) = n_t := by simp [h.le_rows]
  let eqv := finCongr hmin.symm
  have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin n_t ↦ r ≤ (j : ℕ)), (σ j) ^ 2 =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card (Fin n_t)) (Fintype.card (Fin n))) ↦ r ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin Q).singularValues j) ^ 2 := by
    simp_rw [Finset.sum_filter, h.singularValues_eq]
    rw [← eqv.sum_comp]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [eqv]
  rw [hsum]
  exact Q.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le hB

/-! ### Quadratic ROMs, Kronecker redundancy, and unique symmetric operators -/

/-- Self-Kronecker product `q ⊗ q : Fin r × Fin r → ℝ` mapping `(a, b)` to `q a * q b`. -/
def kronVec {r : ℕ} (q : Fin r → ℝ) : Fin r × Fin r → ℝ := fun p ↦ q p.1 * q p.2

/-- Definitional formula for `kronVec`. -/
theorem kronVec_def {r : ℕ} (q : Fin r → ℝ) : kronVec q = fun p ↦ q p.1 * q p.2 := rfl

/-- Coordinate evaluation of `kronVec`. -/
@[simp, grind =] theorem kronVec_apply {r : ℕ} (q : Fin r → ℝ) (p : Fin r × Fin r) :
    kronVec q p = q p.1 * q p.2 := rfl

/-- Exchange symmetry `kronVec q (b, a) = kronVec q (a, b)`. -/
theorem kronVec_swap {r : ℕ} (q : Fin r → ℝ) (a b : Fin r) :
    kronVec q (b, a) = kronVec q (a, b) := mul_comm (q b) (q a)

/-- Column-wise Khatri–Rao self-product `Q_hat ⊙ Q_hat ∈ ℝ^{(r × r) × n_t}`. -/
def khatriRaoSelf {r n_t : ℕ} (Q_hat : Matrix (Fin r) (Fin n_t) ℝ) :
    Matrix (Fin r × Fin r) (Fin n_t) ℝ := fun p m ↦ Q_hat p.1 m * Q_hat p.2 m

/-- Definitional formula for `khatriRaoSelf`. -/
theorem khatriRaoSelf_def {r n_t : ℕ} (Q_hat : Matrix (Fin r) (Fin n_t) ℝ) :
    khatriRaoSelf Q_hat = fun p m ↦ Q_hat p.1 m * Q_hat p.2 m := rfl

/-- Entrywise evaluation of `khatriRaoSelf`. -/
@[simp, grind =] theorem khatriRaoSelf_apply {r n_t : ℕ} (Q_hat : Matrix (Fin r) (Fin n_t) ℝ)
    (p : Fin r × Fin r) (m : Fin n_t) :
    khatriRaoSelf Q_hat p m = Q_hat p.1 m * Q_hat p.2 m := rfl

/-- Quadratic reduced-order operator `q ↦ A_hat *ᵥ q + H_hat *ᵥ (q ⊗ q)`. -/
def quadRomField {r : ℕ} (A_hat : Matrix (Fin r) (Fin r) ℝ)
    (H_hat : Matrix (Fin r) (Fin r × Fin r) ℝ) (q : Fin r → ℝ) : Fin r → ℝ :=
  A_hat *ᵥ q + H_hat *ᵥ kronVec q

/-- Definitional formula for `quadRomField`. -/
theorem quadRomField_def {r : ℕ} (A_hat : Matrix (Fin r) (Fin r) ℝ)
    (H_hat : Matrix (Fin r) (Fin r × Fin r) ℝ) (q : Fin r → ℝ) :
    quadRomField A_hat H_hat q = A_hat *ᵥ q + H_hat *ᵥ kronVec q := rfl

/-- Coordinate evaluation of `quadRomField`. -/
@[simp, grind =] theorem quadRomField_apply {r : ℕ} (A_hat : Matrix (Fin r) (Fin r) ℝ)
    (H_hat : Matrix (Fin r) (Fin r × Fin r) ℝ) (q : Fin r → ℝ) (m : Fin r) :
    quadRomField A_hat H_hat q m = (A_hat *ᵥ q) m + (H_hat *ᵥ kronVec q) m := rfl

/-- Left time-shifted reduced snapshot matrix selecting columns `0, …, n_steps - 1`. -/
def shiftLeftSnapshots {r n_steps : ℕ}
    (Q_hat : Matrix (Fin r) (Fin (n_steps + 1)) ℝ) : Matrix (Fin r) (Fin n_steps) ℝ :=
  fun j m ↦ Q_hat j m.castSucc

/-- Definitional formula for `shiftLeftSnapshots`. -/
theorem shiftLeftSnapshots_def {r n_steps : ℕ} (Q_hat : Matrix (Fin r) (Fin (n_steps + 1)) ℝ) :
    shiftLeftSnapshots Q_hat = fun j m ↦ Q_hat j m.castSucc := rfl

/-- Entrywise evaluation of `shiftLeftSnapshots`. -/
@[simp, grind =] theorem shiftLeftSnapshots_apply {r n_steps : ℕ}
    (Q_hat : Matrix (Fin r) (Fin (n_steps + 1)) ℝ) (j : Fin r) (m : Fin n_steps) :
    shiftLeftSnapshots Q_hat j m = Q_hat j m.castSucc := rfl

/-- Right time-shifted reduced snapshot matrix selecting columns `1, …, n_steps`. -/
def shiftRightSnapshots {r n_steps : ℕ}
    (Q_hat : Matrix (Fin r) (Fin (n_steps + 1)) ℝ) : Matrix (Fin r) (Fin n_steps) ℝ :=
  fun j m ↦ Q_hat j m.succ

/-- Definitional formula for `shiftRightSnapshots`. -/
theorem shiftRightSnapshots_def {r n_steps : ℕ} (Q_hat : Matrix (Fin r) (Fin (n_steps + 1)) ℝ) :
    shiftRightSnapshots Q_hat = fun j m ↦ Q_hat j m.succ := rfl

/-- Entrywise evaluation of `shiftRightSnapshots`. -/
@[simp, grind =] theorem shiftRightSnapshots_apply {r n_steps : ℕ}
    (Q_hat : Matrix (Fin r) (Fin (n_steps + 1)) ℝ) (j : Fin r) (m : Fin n_steps) :
    shiftRightSnapshots Q_hat j m = Q_hat j m.succ := rfl

/-- Exact discrete-time OpInf zero-residual identity for `q_{m + 1} = quadRomField A_d H_d q_m`. -/
theorem shiftSnapshots_quadRomField_eq {r n_steps : ℕ}
    {A_d : Matrix (Fin r) (Fin r) ℝ} {H_d : Matrix (Fin r) (Fin r × Fin r) ℝ}
    {Q_hat : Matrix (Fin r) (Fin (n_steps + 1)) ℝ}
    (hstep : ∀ m : Fin n_steps,
      (fun j ↦ Q_hat j m.succ) = quadRomField A_d H_d (fun j ↦ Q_hat j m.castSucc)) :
    (shiftLeftSnapshots Q_hat)ᵀ * A_dᵀ +
      (khatriRaoSelf (shiftLeftSnapshots Q_hat))ᵀ * H_dᵀ =
      (shiftRightSnapshots Q_hat)ᵀ := by
  ext m j
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, quadRomField, mul_comm] using
    (congrArg (fun v ↦ v j) (hstep m)).symm

/-- Skew-symmetric perturbation in column pair `((0, 1), (1, 0))` for `r ≥ 2`. -/
def skewQuadPerturb {r : ℕ} (hr : 2 ≤ r) (c : ℝ) : Matrix (Fin r) (Fin r × Fin r) ℝ :=
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  fun m p ↦
    if m = i₀ then (if p = (i₀, i₁) then c else if p = (i₁, i₀) then -c else 0) else 0

/-- Definitional formula for `skewQuadPerturb`. -/
theorem skewQuadPerturb_def {r : ℕ} (hr : 2 ≤ r) (c : ℝ) :
    skewQuadPerturb hr c =
      let i₀ : Fin r := ⟨0, by omega⟩
      let i₁ : Fin r := ⟨1, by omega⟩
      fun m p ↦
        if m = i₀ then (if p = (i₀, i₁) then c else if p = (i₁, i₀) then -c else 0) else 0 := rfl

/-- `skewQuadPerturb hr c` is nonzero whenever `c ≠ 0`. -/
theorem skewQuadPerturb_ne_zero {r : ℕ} (hr : 2 ≤ r) {c : ℝ} (hc : c ≠ 0) :
    skewQuadPerturb hr c ≠ 0 := fun h0 ↦ by
  have hentry := congrArg (fun M ↦ M ⟨0, by omega⟩ (⟨0, by omega⟩, ⟨1, by omega⟩)) h0
  simp [skewQuadPerturb, hc] at hentry

/-- `skewQuadPerturb hr c` annihilates `kronVec q` for every `q : Fin r → ℝ`. -/
@[simp, grind =] theorem skewQuadPerturb_mulVec_kronVec {r : ℕ} (hr : 2 ≤ r) (c : ℝ)
    (q : Fin r → ℝ) : skewQuadPerturb hr c *ᵥ kronVec q = 0 := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hne : (i₀, i₁) ≠ (i₁, i₀) := fun h ↦ by
    simpa [i₀, i₁] using congrArg (fun p : Fin r × Fin r ↦ (p.1 : ℕ)) h
  ext m
  by_cases hm : m = i₀
  · subst hm
    have hrow : ∀ p, skewQuadPerturb hr c i₀ p =
        if p = (i₀, i₁) then c else if p = (i₁, i₀) then -c else 0 := fun p ↦ by
      simp [skewQuadPerturb, i₀, i₁]
    simp only [Matrix.mulVec, dotProduct, hrow, kronVec_apply, Pi.zero_apply]
    have hsplit : ∀ p : Fin r × Fin r,
        (if p = (i₀, i₁) then c else if p = (i₁, i₀) then -c else 0) * (q p.1 * q p.2) =
          (if p = (i₀, i₁) then c * (q p.1 * q p.2) else 0) +
          (if p = (i₁, i₀) then (-c) * (q p.1 * q p.2) else 0) := fun p ↦ by
      by_cases hp1 : p = (i₀, i₁)
      · subst hp1; simp [hne]
      · by_cases hp2 : p = (i₁, i₀)
        · subst hp2; simp [hne.symm]
        · simp [hp1, hp2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  · simp [Matrix.mulVec, dotProduct, skewQuadPerturb, hm, i₀]

/-- **Non-uniqueness of the full `r × r²` quadratic operator** for `r ≥ 2`. -/
theorem exists_ne_quadRomField_eq {r : ℕ} (hr : 2 ≤ r)
    (A_hat : Matrix (Fin r) (Fin r) ℝ) (H_hat : Matrix (Fin r) (Fin r × Fin r) ℝ) :
    ∃ H_hat' : Matrix (Fin r) (Fin r × Fin r) ℝ,
      H_hat' ≠ H_hat ∧ ∀ q : Fin r → ℝ, quadRomField A_hat H_hat' q = quadRomField A_hat H_hat q :=
  ⟨H_hat + skewQuadPerturb hr 1, fun heq ↦ skewQuadPerturb_ne_zero hr one_ne_zero
      (add_left_cancel (heq.trans (add_zero _).symm)),
    fun q ↦ by simp [quadRomField, Matrix.add_mulVec]⟩

/-- Non-redundant upper-triangular index pairs `{(a, b) ∈ Fin r × Fin r | a ≤ b}`. -/
abbrev SymPair (r : ℕ) : Type := {p : Fin r × Fin r // p.1 ≤ p.2}

/-- Twice the cardinality of `SymPair r` equals `r * (r + 1)`. -/
theorem two_mul_card_symPair (r : ℕ) : 2 * Fintype.card (SymPair r) = r * (r + 1) := by
  let U : Finset (Fin r × Fin r) := Finset.univ.filter (fun p ↦ p.1 ≤ p.2)
  let L : Finset (Fin r × Fin r) := Finset.univ.filter (fun p ↦ p.2 ≤ p.1)
  let D : Finset (Fin r × Fin r) := Finset.univ.filter (fun p ↦ p.1 = p.2)
  have hU : U.card = Fintype.card (SymPair r) :=
    (Fintype.card_of_subtype U fun _ ↦ Finset.mem_filter.trans (by simp)).symm
  have hUL_union : U ∪ L = Finset.univ := by ext p; simpa [U, L] using le_total p.1 p.2
  have hUL_inter : U ∩ L = D := by
    ext p; simp only [U, L, D, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.symm.le⟩⟩
  have hL_eq_U : L.card = U.card :=
    Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ by simpa [U, L] using hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, by simpa [U, L] using hp, Prod.swap_swap p⟩)
  have hD : D.card = r := by
    refine (Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans
      (Finset.card_fin r)
    · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (rfl : a₁ = a₂)
      exact Prod.ext rfl ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    · exact fun a _ ↦ ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  have hiu := Finset.card_union_add_card_inter U L
  rw [hUL_union, hUL_inter, hD, hL_eq_U, hU, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin] at hiu
  linarith

/-- Exact cardinality `r * (r + 1) / 2` of `SymPair r`. -/
@[simp, grind =] theorem card_symPair (r : ℕ) : Fintype.card (SymPair r) = r * (r + 1) / 2 := by
  have h := two_mul_card_symPair r; omega

/-- Non-redundant quadratic monomial vector `symQuadVec q : SymPair r → ℝ`. -/
def symQuadVec {r : ℕ} (q : Fin r → ℝ) : SymPair r → ℝ := fun p ↦ q p.1.1 * q p.1.2

/-- Definitional formula for `symQuadVec`. -/
theorem symQuadVec_def {r : ℕ} (q : Fin r → ℝ) : symQuadVec q = fun p ↦ q p.1.1 * q p.1.2 := rfl

/-- Coordinate evaluation of `symQuadVec`. -/
@[simp, grind =] theorem symQuadVec_apply {r : ℕ} (q : Fin r → ℝ) (p : SymPair r) :
    symQuadVec q p = q p.1.1 * q p.1.2 := rfl

/-- Evenness `symQuadVec (-q) = symQuadVec q`. -/
@[simp, grind =] theorem symQuadVec_neg {r : ℕ} (q : Fin r → ℝ) :
    symQuadVec (-q) = symQuadVec q := by ext; simp

/-- Non-redundant quadratic snapshot matrix `symKhatriRaoSelf Q_hat ∈ ℝ^{SymPair r × n_t}`. -/
def symKhatriRaoSelf {r n_t : ℕ} (Q_hat : Matrix (Fin r) (Fin n_t) ℝ) :
    Matrix (SymPair r) (Fin n_t) ℝ := fun p m ↦ Q_hat p.1.1 m * Q_hat p.1.2 m

/-- Definitional formula for `symKhatriRaoSelf`. -/
theorem symKhatriRaoSelf_def {r n_t : ℕ} (Q_hat : Matrix (Fin r) (Fin n_t) ℝ) :
    symKhatriRaoSelf Q_hat = fun p m ↦ Q_hat p.1.1 m * Q_hat p.1.2 m := rfl

/-- Entrywise evaluation of `symKhatriRaoSelf`. -/
@[simp, grind =] theorem symKhatriRaoSelf_apply {r n_t : ℕ} (Q_hat : Matrix (Fin r) (Fin n_t) ℝ)
    (p : SymPair r) (m : Fin n_t) :
    symKhatriRaoSelf Q_hat p m = Q_hat p.1.1 m * Q_hat p.1.2 m := rfl

/-- Non-redundant quadratic reduced-order operator `q ↦ A_hat *ᵥ q + H_sym *ᵥ symQuadVec q`. -/
def symQuadRomField {r : ℕ} (A_hat : Matrix (Fin r) (Fin r) ℝ)
    (H_sym : Matrix (Fin r) (SymPair r) ℝ) (q : Fin r → ℝ) : Fin r → ℝ :=
  A_hat *ᵥ q + H_sym *ᵥ symQuadVec q

/-- Definitional formula for `symQuadRomField`. -/
theorem symQuadRomField_def {r : ℕ} (A_hat : Matrix (Fin r) (Fin r) ℝ)
    (H_sym : Matrix (Fin r) (SymPair r) ℝ) (q : Fin r → ℝ) :
    symQuadRomField A_hat H_sym q = A_hat *ᵥ q + H_sym *ᵥ symQuadVec q := rfl

/-- Coordinate evaluation of `symQuadRomField`. -/
@[simp, grind =] theorem symQuadRomField_apply {r : ℕ} (A_hat : Matrix (Fin r) (Fin r) ℝ)
    (H_sym : Matrix (Fin r) (SymPair r) ℝ) (q : Fin r → ℝ) (m : Fin r) :
    symQuadRomField A_hat H_sym q m = (A_hat *ᵥ q) m + (H_sym *ᵥ symQuadVec q) m := rfl

/-- Canonical projection from `Fin r × Fin r` onto `SymPair r` sorting `(a, b)`. -/
def toSymPair {r : ℕ} (p : Fin r × Fin r) : SymPair r := ⟨(min p.1 p.2, max p.1 p.2), min_le_max⟩

/-- Definitional formula for `toSymPair`. -/
theorem toSymPair_def {r : ℕ} (p : Fin r × Fin r) :
    toSymPair p = ⟨(min p.1 p.2, max p.1 p.2), min_le_max⟩ := rfl

/-- `toSymPair` is invariant under `Prod.swap`. -/
@[simp, grind =] theorem toSymPair_swap {r : ℕ} (p : Fin r × Fin r) :
    toSymPair p.swap = toSymPair p := by ext <;> simp [toSymPair, min_comm, max_comm]

/-- On `s : SymPair r`, `toSymPair s.1 = s`. -/
@[simp, grind =] theorem toSymPair_coe {r : ℕ} (s : SymPair r) : toSymPair s.1 = s := by
  rcases s with ⟨⟨a, b⟩, hab⟩; ext <;> simp [toSymPair, hab]

/-- Compression map folding `H_hat ∈ ℝ^{r × r²}` into `ℝ^{r × SymPair r}`. -/
def compressQuadOp {r : ℕ} (H_hat : Matrix (Fin r) (Fin r × Fin r) ℝ) :
    Matrix (Fin r) (SymPair r) ℝ :=
  fun m s ↦ if s.1.1 = s.1.2 then H_hat m s.1 else H_hat m s.1 + H_hat m s.1.swap

/-- Definitional formula for `compressQuadOp`. -/
theorem compressQuadOp_def {r : ℕ} (H_hat : Matrix (Fin r) (Fin r × Fin r) ℝ) :
    compressQuadOp H_hat =
      fun m s ↦ if s.1.1 = s.1.2 then H_hat m s.1 else H_hat m s.1 + H_hat m s.1.swap := rfl

/-- Entrywise evaluation of `compressQuadOp`. -/
@[simp, grind =] theorem compressQuadOp_apply {r : ℕ} (H_hat : Matrix (Fin r) (Fin r × Fin r) ℝ)
    (m : Fin r) (s : SymPair r) :
    compressQuadOp H_hat m s =
      if s.1.1 = s.1.2 then H_hat m s.1 else H_hat m s.1 + H_hat m s.1.swap := rfl

/-- Symmetric lifting map embedding `H_sym ∈ ℝ^{r × SymPair r}` into `ℝ^{r × r²}`. -/
noncomputable def liftSymQuadOp {r : ℕ} (H_sym : Matrix (Fin r) (SymPair r) ℝ) :
    Matrix (Fin r) (Fin r × Fin r) ℝ :=
  fun m p ↦ if p.1 = p.2 then H_sym m (toSymPair p) else (1 / 2 : ℝ) * H_sym m (toSymPair p)

/-- Definitional formula for `liftSymQuadOp`. -/
theorem liftSymQuadOp_def {r : ℕ} (H_sym : Matrix (Fin r) (SymPair r) ℝ) :
    liftSymQuadOp H_sym = fun m p ↦
      if p.1 = p.2 then H_sym m (toSymPair p) else (1 / 2 : ℝ) * H_sym m (toSymPair p) := rfl

/-- Entrywise evaluation of `liftSymQuadOp`. -/
@[simp, grind =] theorem liftSymQuadOp_apply {r : ℕ} (H_sym : Matrix (Fin r) (SymPair r) ℝ)
    (m : Fin r) (p : Fin r × Fin r) :
    liftSymQuadOp H_sym m p =
      if p.1 = p.2 then H_sym m (toSymPair p) else (1 / 2 : ℝ) * H_sym m (toSymPair p) := rfl

/-- `liftSymQuadOp` is a right inverse to `compressQuadOp`. -/
@[simp, grind =] theorem compressQuadOp_liftSymQuadOp {r : ℕ}
    (H_sym : Matrix (Fin r) (SymPair r) ℝ) : compressQuadOp (liftSymQuadOp H_sym) = H_sym := by
  ext m s
  by_cases hdiag : s.1.1 = s.1.2
  · simp [hdiag]
  · have hswap : s.1.2 ≠ s.1.1 := Ne.symm hdiag
    simp only [compressQuadOp_apply, hdiag, ↓reduceIte, liftSymQuadOp_apply, Prod.fst_swap,
      Prod.snd_swap, hswap, toSymPair_swap, toSymPair_coe]
    ring

/-- Compressing `H_hat` preserves quadratic evaluation:
`compressQuadOp H_hat *ᵥ symQuadVec q = H_hat *ᵥ kronVec q`. -/
@[simp, grind =] theorem compressQuadOp_mulVec_symQuadVec {r : ℕ}
    (H_hat : Matrix (Fin r) (Fin r × Fin r) ℝ) (q : Fin r → ℝ) :
    compressQuadOp H_hat *ᵥ symQuadVec q = H_hat *ᵥ kronVec q := by
  ext m
  simp only [Matrix.mulVec, dotProduct, compressQuadOp_apply, symQuadVec_apply, kronVec_apply]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin r × Fin r ↦ p.1 ≤ p.2)]
  have h1 : ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 ≤ p.2),
      H_hat m p * (q p.1 * q p.2) = ∑ s : SymPair r, H_hat m s.1 * (q s.1.1 * q s.1.2) :=
    Finset.sum_bij (fun p hp ↦ (⟨p, (Finset.mem_filter.mp hp).2⟩ : SymPair r))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun s _ ↦ ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩, Subtype.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have h2 : ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ ¬ p.1 ≤ p.2),
      H_hat m p * (q p.1 * q p.2) =
      ∑ s : SymPair r, if s.1.1 = s.1.2 then 0 else H_hat m s.1.swap * (q s.1.1 * q s.1.2) := by
    have hbij : ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ ¬ p.1 ≤ p.2),
        H_hat m p * (q p.1 * q p.2) =
        ∑ s ∈ Finset.univ.filter (fun s : SymPair r ↦ ¬ s.1.1 = s.1.2),
          H_hat m s.1.swap * (q s.1.1 * q s.1.2) := by
      refine Finset.sum_bij (fun p hp ↦ ⟨p.swap, (not_le.mp (Finset.mem_filter.mp hp).2).le⟩)
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (not_le.mp (Finset.mem_filter.mp hp).2).ne⟩)
        (fun _ _ _ _ h ↦ Prod.swap_injective (congrArg Subtype.val h)) ?_
        (fun p _ ↦ by simp [mul_comm (q p.1) (q p.2)])
      intro s hs
      have hlt : s.1.1 < s.1.2 := lt_of_le_of_ne s.2 (Finset.mem_filter.mp hs).2
      exact ⟨s.1.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le_of_gt hlt⟩,
        Subtype.ext (Prod.swap_swap s.1)⟩
    rw [hbij, Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> rfl
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by by_cases hdiag : s.1.1 = s.1.2 <;> simp [hdiag, add_mul]

/-- `symQuadRomField` with `compressQuadOp H_hat` equals `quadRomField A_hat H_hat`. -/
@[simp, grind =] theorem symQuadRomField_compressQuadOp {r : ℕ} (A_hat : Matrix (Fin r) (Fin r) ℝ)
    (H_hat : Matrix (Fin r) (Fin r × Fin r) ℝ) (q : Fin r → ℝ) :
    symQuadRomField A_hat (compressQuadOp H_hat) q = quadRomField A_hat H_hat q := by
  simp [symQuadRomField_def, quadRomField_def]

/-- Lifting `H_sym` preserves quadratic evaluation:
`liftSymQuadOp H_sym *ᵥ kronVec q = H_sym *ᵥ symQuadVec q`. -/
@[simp, grind =] theorem liftSymQuadOp_mulVec_kronVec {r : ℕ}
    (H_sym : Matrix (Fin r) (SymPair r) ℝ) (q : Fin r → ℝ) :
    liftSymQuadOp H_sym *ᵥ kronVec q = H_sym *ᵥ symQuadVec q := by
  rw [← compressQuadOp_mulVec_symQuadVec, compressQuadOp_liftSymQuadOp]

/-- `quadRomField` with `liftSymQuadOp H_sym` equals `symQuadRomField A_hat H_sym`. -/
@[simp, grind =] theorem quadRomField_liftSymQuadOp {r : ℕ} (A_hat : Matrix (Fin r) (Fin r) ℝ)
    (H_sym : Matrix (Fin r) (SymPair r) ℝ) (q : Fin r → ℝ) :
    quadRomField A_hat (liftSymQuadOp H_sym) q = symQuadRomField A_hat H_sym q := by
  simp [quadRomField_def, symQuadRomField_def]

private lemma symPair_vec_eq_zero_of_basis {r : ℕ} {d : SymPair r → ℝ}
    (h1 : ∀ a : Fin r, d ⬝ᵥ symQuadVec (Pi.single a 1) = 0)
    (h2 : ∀ a b : Fin r, a < b → d ⬝ᵥ symQuadVec (Pi.single a 1 + Pi.single b 1) = 0) :
    d = 0 := by
  have hdiag : ∀ a : Fin r, d ⟨(a, a), le_rfl⟩ = 0 := fun a ↦ by
    have hm := h1 a; simp only [dotProduct, symQuadVec_apply] at hm
    rw [Finset.sum_eq_single ⟨(a, a), le_rfl⟩] at hm
    · simpa using hm
    · intro p _ hp
      by_cases hp1 : p.1.1 = a
      · simp [Pi.single_eq_of_ne (fun hp2 ↦ hp (Subtype.ext (Prod.ext hp1 hp2)))]
      · simp [Pi.single_eq_of_ne hp1]
    · simp
  ext ⟨⟨a, b⟩, hab⟩
  rcases eq_or_ne a b with rfl | hne
  · simpa using hdiag a
  · have hlt : a < b := lt_of_le_of_ne hab hne
    have hm := h2 a b hlt; simp only [dotProduct, symQuadVec_apply] at hm
    rw [Finset.sum_eq_single ⟨(a, b), hab⟩] at hm
    · simpa [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm] using hm
    · intro p _ hp
      rcases eq_or_ne p.1.1 p.1.2 with hpdiag | hpne
      · rw [show p = ⟨(p.1.1, p.1.1), le_rfl⟩ from Subtype.ext (Prod.ext rfl hpdiag.symm),
          hdiag p.1.1, zero_mul]
      · have hplt : p.1.1 < p.1.2 := lt_of_le_of_ne p.2 hpne
        by_cases hp1 : p.1.1 = a ∨ p.1.1 = b
        · by_cases hp2 : p.1.2 = a ∨ p.1.2 = b
          · exfalso
            rcases hp1 with hp1 | hp1 <;> rcases hp2 with hp2 | hp2
            · exact hpne (hp1.trans hp2.symm)
            · exact hp (Subtype.ext (Prod.ext hp1 hp2))
            · exact absurd (hp1 ▸ hp2 ▸ hplt) (lt_asymm hlt)
            · exact hpne (hp1.trans hp2.symm)
          · push Not at hp2; simp [Pi.single_eq_of_ne hp2.1, Pi.single_eq_of_ne hp2.2]
        · push Not at hp1; simp [Pi.single_eq_of_ne hp1.1, Pi.single_eq_of_ne hp1.2]
    · simp

/-- **Exact uniqueness of the non-redundant symmetric quadratic operator.** -/
theorem mulVec_symQuadVec_eq_forall_iff {r : ℕ} {H₁ H₂ : Matrix (Fin r) (SymPair r) ℝ} :
    (∀ q : Fin r → ℝ, H₁ *ᵥ symQuadVec q = H₂ *ᵥ symQuadVec q) ↔ H₁ = H₂ := by
  refine ⟨fun h ↦ sub_eq_zero.mp (funext fun m ↦ symPair_vec_eq_zero_of_basis
    (fun a ↦ ?_) (fun a b _ ↦ ?_)), fun h _ ↦ by rw [h]⟩
  · change (H₁ m - H₂ m) ⬝ᵥ _ = 0
    simpa [Matrix.mulVec, sub_dotProduct] using sub_eq_zero.mpr (congrFun (h (Pi.single a 1)) m)
  · change (H₁ m - H₂ m) ⬝ᵥ _ = 0
    simpa [Matrix.mulVec, sub_dotProduct] using
      sub_eq_zero.mpr (congrFun (h (Pi.single a 1 + Pi.single b 1)) m)

/-- **Simultaneous uniqueness of linear and symmetric quadratic ROM operators.** -/
theorem symQuadRomField_eq_forall_iff {r : ℕ}
    {A₁ A₂ : Matrix (Fin r) (Fin r) ℝ} {H₁ H₂ : Matrix (Fin r) (SymPair r) ℝ} :
    (∀ q : Fin r → ℝ, symQuadRomField A₁ H₁ q = symQuadRomField A₂ H₂ q) ↔ A₁ = A₂ ∧ H₁ = H₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, hH⟩ _ ↦ by rw [hA, hH]⟩
  have hH : H₁ = H₂ := mulVec_symQuadVec_eq_forall_iff.mp fun q ↦ by
    ext m
    have hpos := congrArg (fun v ↦ v m) (h q)
    have hneg := congrArg (fun v ↦ v m) (h (-q))
    simp only [symQuadRomField_apply, Matrix.mulVec_neg, Pi.neg_apply, symQuadVec_neg] at hpos hneg
    linarith
  refine ⟨?_, hH⟩
  subst hH; ext m j
  simpa [Matrix.mulVec_single] using add_right_cancel (congrArg (fun v ↦ v m) (h (Pi.single j 1)))

/-! ### Tikhonov-regularized OpInf least squares, row-wise decoupling, and global `∃!` -/

open scoped Matrix.Norms.Frobenius in
/-- Full-Frobenius single-domain OpInf objective with redundant `r × r²` operator `H_hat`. -/
noncomputable def sdOpInfObjective {r n_t : ℕ}
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) (lam_l lam_q : ℝ)
    (A_hat : Matrix (Fin r) (Fin r) ℝ) (H_hat : Matrix (Fin r) (Fin r × Fin r) ℝ) : ℝ :=
  ‖Q_hatᵀ * A_hatᵀ + (khatriRaoSelf Q_hat)ᵀ * H_hatᵀ - Q_dotᵀ‖ ^ 2 +
    lam_l * ‖A_hat‖ ^ 2 + lam_q * ‖H_hat‖ ^ 2

open scoped Matrix.Norms.Frobenius in
/-- Definitional formula for `sdOpInfObjective`. -/
theorem sdOpInfObjective_def {r n_t : ℕ}
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) (lam_l lam_q : ℝ)
    (A_hat : Matrix (Fin r) (Fin r) ℝ) (H_hat : Matrix (Fin r) (Fin r × Fin r) ℝ) :
    sdOpInfObjective Q_hat Q_dot lam_l lam_q A_hat H_hat =
      ‖Q_hatᵀ * A_hatᵀ + (khatriRaoSelf Q_hat)ᵀ * H_hatᵀ - Q_dotᵀ‖ ^ 2 +
        lam_l * ‖A_hat‖ ^ 2 + lam_q * ‖H_hat‖ ^ 2 := rfl

open scoped Matrix.Norms.Frobenius in
/-- Full-Frobenius single-domain OpInf objective with non-redundant `SymPair r` operator. -/
noncomputable def sdSymOpInfObjective {r n_t : ℕ}
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) (lam_l lam_q : ℝ)
    (A_hat : Matrix (Fin r) (Fin r) ℝ) (H_sym : Matrix (Fin r) (SymPair r) ℝ) : ℝ :=
  ‖Q_hatᵀ * A_hatᵀ + (symKhatriRaoSelf Q_hat)ᵀ * H_symᵀ - Q_dotᵀ‖ ^ 2 +
    lam_l * ‖A_hat‖ ^ 2 + lam_q * ‖H_sym‖ ^ 2

open scoped Matrix.Norms.Frobenius in
/-- Definitional formula for `sdSymOpInfObjective`. -/
theorem sdSymOpInfObjective_def {r n_t : ℕ}
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) (lam_l lam_q : ℝ)
    (A_hat : Matrix (Fin r) (Fin r) ℝ) (H_sym : Matrix (Fin r) (SymPair r) ℝ) :
    sdSymOpInfObjective Q_hat Q_dot lam_l lam_q A_hat H_sym =
      ‖Q_hatᵀ * A_hatᵀ + (symKhatriRaoSelf Q_hat)ᵀ * H_symᵀ - Q_dotᵀ‖ ^ 2 +
        lam_l * ‖A_hat‖ ^ 2 + lam_q * ‖H_sym‖ ^ 2 := rfl

/-- At `lam_q = 0` and `r ≥ 2`, `skewQuadPerturb hr c` leaves `sdOpInfObjective` invariant. -/
theorem sdOpInfObjective_add_skewQuadPerturb_zero {r n_t : ℕ} (hr : 2 ≤ r)
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) (lam_l : ℝ)
    (A_hat : Matrix (Fin r) (Fin r) ℝ) (H_hat : Matrix (Fin r) (Fin r × Fin r) ℝ) (c : ℝ) :
    sdOpInfObjective Q_hat Q_dot lam_l 0 A_hat (H_hat + skewQuadPerturb hr c) =
      sdOpInfObjective Q_hat Q_dot lam_l 0 A_hat H_hat := by
  have hzero : (khatriRaoSelf Q_hat)ᵀ * (skewQuadPerturb hr c)ᵀ = 0 := by
    ext k m; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using
      congrArg (fun v ↦ v m) (skewQuadPerturb_mulVec_kronVec hr c (fun j ↦ Q_hat j k))
  simp [sdOpInfObjective, Matrix.transpose_add, Matrix.mul_add, hzero]

/-- **Non-uniqueness of unregularized full quadratic OpInf** (`r ≥ 2`, `lam_q = 0`). -/
theorem not_existsUnique_minimizer_sdOpInfObjective_zero {r n_t : ℕ} (hr : 2 ≤ r)
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) (lam_l : ℝ) :
    ¬ ∃! p : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r × Fin r) ℝ,
        ∀ p' : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r × Fin r) ℝ,
          sdOpInfObjective Q_hat Q_dot lam_l 0 p.1 p.2 ≤
            sdOpInfObjective Q_hat Q_dot lam_l 0 p'.1 p'.2 := by
  rintro ⟨⟨A_hat, H_hat⟩, hmin, huniq⟩
  have hmin' : ∀ p' : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r × Fin r) ℝ,
      sdOpInfObjective Q_hat Q_dot lam_l 0 A_hat (H_hat + skewQuadPerturb hr 1) ≤
        sdOpInfObjective Q_hat Q_dot lam_l 0 p'.1 p'.2 := fun p' ↦ by
    rw [sdOpInfObjective_add_skewQuadPerturb_zero hr]; exact hmin p'
  have heq := congrArg Prod.snd (huniq (A_hat, H_hat + skewQuadPerturb hr 1) hmin')
  exact skewQuadPerturb_ne_zero hr one_ne_zero (add_left_cancel (heq.trans (add_zero _).symm))

/-- Per-row Tikhonov OpInf objective for row `m : Fin r` with full `r²` quadratic row vector. -/
noncomputable def sdRowOpInfObjective {r n_t : ℕ}
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) (lam_l lam_q : ℝ) (m : Fin r)
    (a_row : Fin r → ℝ) (h_row : Fin r × Fin r → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (Q_hatᵀ *ᵥ a_row + (khatriRaoSelf Q_hat)ᵀ *ᵥ h_row - Q_dot m)‖ ^ 2 +
    lam_l * ‖WithLp.toLp 2 a_row‖ ^ 2 + lam_q * ‖WithLp.toLp 2 h_row‖ ^ 2

/-- Definitional formula for `sdRowOpInfObjective`. -/
theorem sdRowOpInfObjective_def {r n_t : ℕ}
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) (lam_l lam_q : ℝ) (m : Fin r)
    (a_row : Fin r → ℝ) (h_row : Fin r × Fin r → ℝ) :
    sdRowOpInfObjective Q_hat Q_dot lam_l lam_q m a_row h_row =
      ‖WithLp.toLp 2 (Q_hatᵀ *ᵥ a_row + (khatriRaoSelf Q_hat)ᵀ *ᵥ h_row - Q_dot m)‖ ^ 2 +
        lam_l * ‖WithLp.toLp 2 a_row‖ ^ 2 + lam_q * ‖WithLp.toLp 2 h_row‖ ^ 2 := rfl

/-- Per-row Tikhonov OpInf objective for row `m : Fin r` with `SymPair r` quadratic row vector. -/
noncomputable def sdRowSymOpInfObjective {r n_t : ℕ}
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) (lam_l lam_q : ℝ) (m : Fin r)
    (a_row : Fin r → ℝ) (h_row : SymPair r → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (Q_hatᵀ *ᵥ a_row + (symKhatriRaoSelf Q_hat)ᵀ *ᵥ h_row - Q_dot m)‖ ^ 2 +
    lam_l * ‖WithLp.toLp 2 a_row‖ ^ 2 + lam_q * ‖WithLp.toLp 2 h_row‖ ^ 2

/-- Definitional formula for `sdRowSymOpInfObjective`. -/
theorem sdRowSymOpInfObjective_def {r n_t : ℕ}
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) (lam_l lam_q : ℝ) (m : Fin r)
    (a_row : Fin r → ℝ) (h_row : SymPair r → ℝ) :
    sdRowSymOpInfObjective Q_hat Q_dot lam_l lam_q m a_row h_row =
      ‖WithLp.toLp 2 (Q_hatᵀ *ᵥ a_row + (symKhatriRaoSelf Q_hat)ᵀ *ᵥ h_row - Q_dot m)‖ ^ 2 +
        lam_l * ‖WithLp.toLp 2 a_row‖ ^ 2 + lam_q * ‖WithLp.toLp 2 h_row‖ ^ 2 := rfl

private lemma euclidean_norm_toLp_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : ι, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Real.norm_eq_abs, sq_abs]

open scoped Matrix.Norms.Frobenius in
private lemma opInfObjective_eq_sum_rows_gen {r n_t : ℕ} {κ : Type*} [Fintype κ]
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) (Z : Matrix κ (Fin n_t) ℝ)
    (lam_l lam_q : ℝ) (A_hat : Matrix (Fin r) (Fin r) ℝ) (H : Matrix (Fin r) κ ℝ) :
    ‖Q_hatᵀ * A_hatᵀ + Zᵀ * Hᵀ - Q_dotᵀ‖ ^ 2 + lam_l * ‖A_hat‖ ^ 2 + lam_q * ‖H‖ ^ 2 =
      ∑ m : Fin r, (‖WithLp.toLp 2 (Q_hatᵀ *ᵥ A_hat m + Zᵀ *ᵥ H m - Q_dot m)‖ ^ 2 +
        lam_l * ‖WithLp.toLp 2 (A_hat m)‖ ^ 2 + lam_q * ‖WithLp.toLp 2 (H m)‖ ^ 2) := by
  rw [frobenius_norm_sq_eq, frobenius_norm_sq_eq A_hat, frobenius_norm_sq_eq H]
  simp_rw [euclidean_norm_toLp_sq, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  rw [show ∑ m : Fin r, ∑ k : Fin n_t, ((Q_hatᵀ * A_hatᵀ + Zᵀ * Hᵀ - Q_dotᵀ) k m) ^ 2 =
      ∑ m : Fin r, ∑ k : Fin n_t, ((Q_hatᵀ *ᵥ A_hat m + Zᵀ *ᵥ H m - Q_dot m) k) ^ 2 from
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]]

/-- **Row-wise additive decoupling of `sdOpInfObjective`.** -/
theorem sdOpInfObjective_eq_sum_rows {r n_t : ℕ}
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) (lam_l lam_q : ℝ)
    (A_hat : Matrix (Fin r) (Fin r) ℝ) (H_hat : Matrix (Fin r) (Fin r × Fin r) ℝ) :
    sdOpInfObjective Q_hat Q_dot lam_l lam_q A_hat H_hat =
      ∑ m : Fin r, sdRowOpInfObjective Q_hat Q_dot lam_l lam_q m (A_hat m) (H_hat m) :=
  opInfObjective_eq_sum_rows_gen Q_hat Q_dot (khatriRaoSelf Q_hat) lam_l lam_q A_hat H_hat

/-- **Row-wise additive decoupling of `sdSymOpInfObjective`.** -/
theorem sdSymOpInfObjective_eq_sum_rows {r n_t : ℕ}
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) (lam_l lam_q : ℝ)
    (A_hat : Matrix (Fin r) (Fin r) ℝ) (H_sym : Matrix (Fin r) (SymPair r) ℝ) :
    sdSymOpInfObjective Q_hat Q_dot lam_l lam_q A_hat H_sym =
      ∑ m : Fin r, sdRowSymOpInfObjective Q_hat Q_dot lam_l lam_q m (A_hat m) (H_sym m) :=
  opInfObjective_eq_sum_rows_gen Q_hat Q_dot (symKhatriRaoSelf Q_hat) lam_l lam_q A_hat H_sym

private lemma sum_minimizer_iff_forall_row {r : ℕ} {α β : Type*}
    (J : Fin r → (α → ℝ) → (β → ℝ) → ℝ) (A : Matrix (Fin r) α ℝ) (H : Matrix (Fin r) β ℝ) :
    (∀ (A' : Matrix (Fin r) α ℝ) (H' : Matrix (Fin r) β ℝ),
      ∑ m : Fin r, J m (A m) (H m) ≤ ∑ m : Fin r, J m (A' m) (H' m)) ↔
      ∀ m : Fin r, ∀ (a' : α → ℝ) (h' : β → ℝ), J m (A m) (H m) ≤ J m a' h' := by
  refine ⟨fun h m a' h' ↦ ?_, fun h A' H' ↦ Finset.sum_le_sum fun m _ ↦ h m (A' m) (H' m)⟩
  have hle := sub_nonneg.mpr (h (fun k ↦ if k = m then a' else A k)
    (fun k ↦ if k = m then h' else H k))
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single m] at hle
  · simpa only [↓reduceIte, sub_nonneg] using hle
  · intro k _ hkm; simp [hkm]
  · simp

/-- `(A_hat, H_hat)` globally minimizes `sdOpInfObjective` iff each row minimizes
`sdRowOpInfObjective`. -/
theorem minimizer_sdOpInfObjective_iff_forall_row {r n_t : ℕ}
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) (lam_l lam_q : ℝ)
    (A_hat : Matrix (Fin r) (Fin r) ℝ) (H_hat : Matrix (Fin r) (Fin r × Fin r) ℝ) :
    (∀ (A' : Matrix (Fin r) (Fin r) ℝ) (H' : Matrix (Fin r) (Fin r × Fin r) ℝ),
      sdOpInfObjective Q_hat Q_dot lam_l lam_q A_hat H_hat ≤
        sdOpInfObjective Q_hat Q_dot lam_l lam_q A' H') ↔
      ∀ m : Fin r, ∀ (a' : Fin r → ℝ) (h' : Fin r × Fin r → ℝ),
        sdRowOpInfObjective Q_hat Q_dot lam_l lam_q m (A_hat m) (H_hat m) ≤
          sdRowOpInfObjective Q_hat Q_dot lam_l lam_q m a' h' := by
  simp_rw [sdOpInfObjective_eq_sum_rows]; exact sum_minimizer_iff_forall_row _ A_hat H_hat

/-- `(A_hat, H_sym)` globally minimizes `sdSymOpInfObjective` iff each row minimizes
`sdRowSymOpInfObjective`. -/
theorem minimizer_sdSymOpInfObjective_iff_forall_row {r n_t : ℕ}
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) (lam_l lam_q : ℝ)
    (A_hat : Matrix (Fin r) (Fin r) ℝ) (H_sym : Matrix (Fin r) (SymPair r) ℝ) :
    (∀ (A' : Matrix (Fin r) (Fin r) ℝ) (H' : Matrix (Fin r) (SymPair r) ℝ),
      sdSymOpInfObjective Q_hat Q_dot lam_l lam_q A_hat H_sym ≤
        sdSymOpInfObjective Q_hat Q_dot lam_l lam_q A' H') ↔
      ∀ m : Fin r, ∀ (a' : Fin r → ℝ) (h' : SymPair r → ℝ),
        sdRowSymOpInfObjective Q_hat Q_dot lam_l lam_q m (A_hat m) (H_sym m) ≤
          sdRowSymOpInfObjective Q_hat Q_dot lam_l lam_q m a' h' := by
  simp_rw [sdSymOpInfObjective_eq_sum_rows]; exact sum_minimizer_iff_forall_row _ A_hat H_sym

/-- Design matrix `D = [Q_hatᵀ, (symKhatriRaoSelf Q_hat)ᵀ] ∈ ℝ^{n_t × (Fin r ⊕ SymPair r)}`. -/
def sdSymDesignMatrix {r n_t : ℕ} (Q_hat : Matrix (Fin r) (Fin n_t) ℝ) :
    Matrix (Fin n_t) (Fin r ⊕ SymPair r) ℝ :=
  fun k idx ↦ Sum.elim (fun j ↦ Q_hat j k) (fun p ↦ symKhatriRaoSelf Q_hat p k) idx

/-- Definitional formula for `sdSymDesignMatrix`. -/
theorem sdSymDesignMatrix_def {r n_t : ℕ} (Q_hat : Matrix (Fin r) (Fin n_t) ℝ) :
    sdSymDesignMatrix Q_hat =
      fun k idx ↦ Sum.elim (fun j ↦ Q_hat j k) (fun p ↦ symKhatriRaoSelf Q_hat p k) idx := rfl

/-- Left block evaluation of `sdSymDesignMatrix`. -/
@[simp, grind =] theorem sdSymDesignMatrix_inl {r n_t : ℕ} (Q_hat : Matrix (Fin r) (Fin n_t) ℝ)
    (k : Fin n_t) (j : Fin r) : sdSymDesignMatrix Q_hat k (.inl j) = Q_hat j k := rfl

/-- Right block evaluation of `sdSymDesignMatrix`. -/
@[simp, grind =] theorem sdSymDesignMatrix_inr {r n_t : ℕ} (Q_hat : Matrix (Fin r) (Fin n_t) ℝ)
    (k : Fin n_t) (p : SymPair r) :
    sdSymDesignMatrix Q_hat k (.inr p) = symKhatriRaoSelf Q_hat p k := rfl

/-- Diagonal Tikhonov penalty matrix `Λ = diag(lam_l I_r, lam_q I_{r(r+1)/2})`. -/
def sdSymPenaltyMatrix (r : ℕ) (lam_l lam_q : ℝ) :
    Matrix (Fin r ⊕ SymPair r) (Fin r ⊕ SymPair r) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ : Fin r ↦ lam_l) (fun _ : SymPair r ↦ lam_q))

/-- Definitional formula for `sdSymPenaltyMatrix`. -/
theorem sdSymPenaltyMatrix_def (r : ℕ) (lam_l lam_q : ℝ) :
    sdSymPenaltyMatrix r lam_l lam_q =
      Matrix.diagonal (Sum.elim (fun _ : Fin r ↦ lam_l) (fun _ : SymPair r ↦ lam_q)) := rfl

/-- Closed-form normal-equation solution matrix `(Dᵀ * D + Λ)⁻¹ * Dᵀ * Q_dotᵀ`. -/
noncomputable def sdSymNormalSol {r n_t : ℕ}
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) (lam_l lam_q : ℝ) :
    Matrix (Fin r ⊕ SymPair r) (Fin r) ℝ :=
  ((sdSymDesignMatrix Q_hat)ᵀ * sdSymDesignMatrix Q_hat + sdSymPenaltyMatrix r lam_l lam_q)⁻¹ *
    (sdSymDesignMatrix Q_hat)ᵀ * Q_dotᵀ

/-- Definitional formula for `sdSymNormalSol`. -/
theorem sdSymNormalSol_def {r n_t : ℕ}
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) (lam_l lam_q : ℝ) :
    sdSymNormalSol Q_hat Q_dot lam_l lam_q =
      ((sdSymDesignMatrix Q_hat)ᵀ * sdSymDesignMatrix Q_hat +
        sdSymPenaltyMatrix r lam_l lam_q)⁻¹ * (sdSymDesignMatrix Q_hat)ᵀ * Q_dotᵀ := rfl

/-- When `lam_l = lam_q = lam`, `sdSymNormalSol` equals `Matrix.tikhonovMatrix` times `Q_dotᵀ`. -/
theorem sdSymNormalSol_eq_tikhonovMatrix_mul {r n_t : ℕ}
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) (lam : ℝ) :
    sdSymNormalSol Q_hat Q_dot lam lam =
      (sdSymDesignMatrix Q_hat).tikhonovMatrix lam * Q_dotᵀ := by
  have hΛ : sdSymPenaltyMatrix r lam lam = lam • 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [sdSymPenaltyMatrix, Matrix.diagonal_apply, Matrix.one_apply]
  simp [sdSymNormalSol, Matrix.tikhonovMatrix_def, hΛ]

/-- Learned linear ROM operator `A_hat ∈ ℝ^{r × r}` extracted from `sdSymNormalSol`. -/
noncomputable def sdSymLearnedLin {r n_t : ℕ}
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) (lam_l lam_q : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  fun m j ↦ sdSymNormalSol Q_hat Q_dot lam_l lam_q (.inl j) m

/-- Definitional formula for `sdSymLearnedLin`. -/
theorem sdSymLearnedLin_def {r n_t : ℕ}
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) (lam_l lam_q : ℝ) :
    sdSymLearnedLin Q_hat Q_dot lam_l lam_q =
      fun m j ↦ sdSymNormalSol Q_hat Q_dot lam_l lam_q (.inl j) m := rfl

/-- Learned non-redundant quadratic ROM operator `H_sym ∈ ℝ^{r × SymPair r}`. -/
noncomputable def sdSymLearnedQuad {r n_t : ℕ}
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) (lam_l lam_q : ℝ) : Matrix (Fin r) (SymPair r) ℝ :=
  fun m p ↦ sdSymNormalSol Q_hat Q_dot lam_l lam_q (.inr p) m

/-- Definitional formula for `sdSymLearnedQuad`. -/
theorem sdSymLearnedQuad_def {r n_t : ℕ}
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) (lam_l lam_q : ℝ) :
    sdSymLearnedQuad Q_hat Q_dot lam_l lam_q =
      fun m p ↦ sdSymNormalSol Q_hat Q_dot lam_l lam_q (.inr p) m := rfl

/-- Unique global minimizer `(Dᵀ * D + Matrix.diagonal w)⁻¹ *ᵥ (Dᵀ *ᵥ y)` for weighted
Tikhonov-regularized Euclidean least squares with strictly positive diagonal weights `w > 0`. -/
theorem weighted_tikhonov_unique_min {β α : Type*} [Fintype β] [Fintype α] [DecidableEq α]
    (D : Matrix β α ℝ) (y : β → ℝ) {w : α → ℝ} (hw : ∀ i, 0 < w i) :
    let x_star := (Dᵀ * D + Matrix.diagonal w)⁻¹ *ᵥ (Dᵀ *ᵥ y)
    let J := fun x : α → ℝ ↦ (∑ b : β, ((D *ᵥ x - y) b) ^ 2) + ∑ i : α, w i * (x i) ^ 2
    (∀ x : α → ℝ, J x_star ≤ J x) ∧
      ∀ x' : α → ℝ, (∀ x : α → ℝ, J x' ≤ J x) → x' = x_star := by
  intro x_star J
  set P := Dᵀ * D + Matrix.diagonal w
  have hP : P.PosDef := (Matrix.posDef_diagonal_iff.mpr hw).posSemidef_add
    (by simpa [real_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self D)
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hnorm : P *ᵥ x_star = Dᵀ *ᵥ y := by
    dsimp [x_star]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hdet, Matrix.one_mulVec]
  have hstat : Dᵀ *ᵥ (D *ᵥ x_star - y) + Matrix.diagonal w *ᵥ x_star = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_add_eq_add_sub, ← Matrix.add_mulVec, hnorm,
      sub_self]
  have hexcess : ∀ x : α → ℝ, J x - J x_star =
      (∑ b : β, ((D *ᵥ (x - x_star)) b) ^ 2) + ∑ i : α, w i * ((x - x_star) i) ^ 2 := fun x ↦ by
    set d := x - x_star
    have hx : x = x_star + d := (add_sub_cancel x_star x).symm
    have hcross : (∑ b : β, (D *ᵥ x_star - y) b * (D *ᵥ d) b) +
        ∑ i : α, w i * x_star i * d i = 0 := by
      have hdot0 := congrArg (fun v ↦ d ⬝ᵥ v) hstat
      have h1 : d ⬝ᵥ (Dᵀ *ᵥ (D *ᵥ x_star - y)) = ∑ b : β, (D *ᵥ x_star - y) b * (D *ᵥ d) b := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          ring
      have h2 : d ⬝ᵥ (Matrix.diagonal w *ᵥ x_star) = ∑ i : α, w i * x_star i * d i := by
        simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [dotProduct_zero, dotProduct_add, h1, h2] at hdot0; exact hdot0
    have hres : ∑ b : β, ((D *ᵥ x - y) b) ^ 2 = (∑ b : β, ((D *ᵥ x_star - y) b) ^ 2) +
        2 * (∑ b : β, (D *ᵥ x_star - y) b * (D *ᵥ d) b) + ∑ b : β, ((D *ᵥ d) b) ^ 2 := by
      have hexp : ∀ b : β, ((D *ᵥ x - y) b) ^ 2 = ((D *ᵥ x_star - y) b) ^ 2 +
          2 * ((D *ᵥ x_star - y) b * (D *ᵥ d) b) + ((D *ᵥ d) b) ^ 2 := fun b ↦ by
        rw [show (D *ᵥ x - y) b = (D *ᵥ x_star - y) b + (D *ᵥ d) b by
          rw [hx, Matrix.mulVec_add]; simp [sub_add_eq_add_sub]]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hpen : ∑ i : α, w i * (x i) ^ 2 = (∑ i : α, w i * (x_star i) ^ 2) +
        2 * (∑ i : α, w i * x_star i * d i) + ∑ i : α, w i * (d i) ^ 2 := by
      have hexp : ∀ i : α, w i * (x i) ^ 2 =
          w i * (x_star i) ^ 2 + 2 * (w i * x_star i * d i) + w i * (d i) ^ 2 := fun i ↦ by
        rw [hx]; simp; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only [J]; rw [hres, hpen]; linarith
  refine ⟨fun x ↦ ?_, fun x' hx' ↦ ?_⟩
  · have hex := hexcess x
    have hnn1 : 0 ≤ ∑ b : β, ((D *ᵥ (x - x_star)) b) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∑ i : α, w i * ((x - x_star) i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _)
    linarith
  · have hle : J x' ≤ J x_star := hx' x_star
    have hex := hexcess x'
    have hnn1 : 0 ≤ ∑ b : β, ((D *ᵥ (x' - x_star)) b) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_eq : ∑ i : α, w i * ((x' - x_star) i) ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg ((x' - x_star) i)))).mp hsum_eq
    ext i
    rcases mul_eq_zero.mp (hall i (Finset.mem_univ i)) with hw0 | hsq
    · exact absurd hw0 (hw i).ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma row_tikhonov_unique_gen {r n_t : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) (Z : Matrix κ (Fin n_t) ℝ)
    {lam_l lam_q : ℝ} (hlam_l : 0 < lam_l) (hlam_q : 0 < lam_q) (m : Fin r) :
    let D : Matrix (Fin n_t) (Fin r ⊕ κ) ℝ :=
      fun k idx ↦ Sum.elim (fun j ↦ Q_hat j k) (fun p ↦ Z p k) idx
    let w : Fin r ⊕ κ → ℝ := Sum.elim (fun _ ↦ lam_l) (fun _ ↦ lam_q)
    let x_star := (Dᵀ * D + Matrix.diagonal w)⁻¹ *ᵥ (Dᵀ *ᵥ Q_dot m)
    let rowJ := fun (a : Fin r → ℝ) (h : κ → ℝ) ↦
      ‖WithLp.toLp 2 (Q_hatᵀ *ᵥ a + Zᵀ *ᵥ h - Q_dot m)‖ ^ 2 +
        lam_l * ‖WithLp.toLp 2 a‖ ^ 2 + lam_q * ‖WithLp.toLp 2 h‖ ^ 2
    (∀ (a' : Fin r → ℝ) (h' : κ → ℝ),
      rowJ (fun j ↦ x_star (.inl j)) (fun p ↦ x_star (.inr p)) ≤ rowJ a' h') ∧
      ∀ (a' : Fin r → ℝ) (h' : κ → ℝ),
        (∀ (a'' : Fin r → ℝ) (h'' : κ → ℝ), rowJ a' h' ≤ rowJ a'' h'') →
        a' = (fun j ↦ x_star (.inl j)) ∧ h' = (fun p ↦ x_star (.inr p)) := by
  intro D w x_star rowJ
  obtain ⟨hmin, huniq⟩ := weighted_tikhonov_unique_min D (Q_dot m) (w := w)
    (fun idx ↦ by rcases idx with _ | _ <;> assumption)
  have heq_J : ∀ (a : Fin r → ℝ) (h : κ → ℝ),
      rowJ a h = (∑ k : Fin n_t, ((D *ᵥ Sum.elim a h - Q_dot m) k) ^ 2) +
        ∑ idx : Fin r ⊕ κ, w idx * (Sum.elim a h idx) ^ 2 := fun a h ↦ by
    dsimp only [rowJ]; rw [euclidean_norm_toLp_sq, euclidean_norm_toLp_sq, euclidean_norm_toLp_sq]
    rw [show D *ᵥ Sum.elim a h = Q_hatᵀ *ᵥ a + Zᵀ *ᵥ h by
        ext k; simp [D, Matrix.mulVec, dotProduct, Fintype.sum_sum_type],
      show ∑ idx : Fin r ⊕ κ, w idx * (Sum.elim a h idx) ^ 2 =
        lam_l * (∑ j : Fin r, (a j) ^ 2) + lam_q * (∑ p : κ, (h p) ^ 2) by
        simp [w, Fintype.sum_sum_type, ← Finset.mul_sum], add_assoc]
  have hcol : Sum.elim (fun j ↦ x_star (.inl j)) (fun p ↦ x_star (.inr p)) = x_star := by
    ext (_ | _) <;> rfl
  refine ⟨fun a' h' ↦ by rw [heq_J, heq_J, hcol]; exact hmin (Sum.elim a' h'), fun a' h' hopt ↦ ?_⟩
  have heq : Sum.elim a' h' = Sum.elim (fun j ↦ x_star (.inl j)) (fun p ↦ x_star (.inr p)) :=
    (huniq (Sum.elim a' h') fun x ↦ by
      dsimp only; rw [show x = Sum.elim (fun j ↦ x (.inl j)) (fun p ↦ x (.inr p)) by
        ext (_ | _) <;> rfl, ← heq_J, ← heq_J]
      exact hopt _ _).trans hcol.symm
  exact ⟨funext fun j ↦ congrArg (fun v ↦ v (.inl j)) heq,
    funext fun p ↦ congrArg (fun v ↦ v (.inr p)) heq⟩

/-- For `0 < lam_l` and `0 < lam_q`, `(sdSymLearnedLin m, sdSymLearnedQuad m)` uniquely minimizes
the per-row symmetric OpInf objective `sdRowSymOpInfObjective`. -/
theorem isUniqueMinimizer_sdSymLearned_row {r n_t : ℕ}
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) {lam_l lam_q : ℝ}
    (hlam_l : 0 < lam_l) (hlam_q : 0 < lam_q) (m : Fin r) :
    (∀ (a' : Fin r → ℝ) (h' : SymPair r → ℝ),
      sdRowSymOpInfObjective Q_hat Q_dot lam_l lam_q m
        (sdSymLearnedLin Q_hat Q_dot lam_l lam_q m)
        (sdSymLearnedQuad Q_hat Q_dot lam_l lam_q m) ≤
        sdRowSymOpInfObjective Q_hat Q_dot lam_l lam_q m a' h') ∧
      ∀ (a' : Fin r → ℝ) (h' : SymPair r → ℝ),
        (∀ (a'' : Fin r → ℝ) (h'' : SymPair r → ℝ),
          sdRowSymOpInfObjective Q_hat Q_dot lam_l lam_q m a' h' ≤
            sdRowSymOpInfObjective Q_hat Q_dot lam_l lam_q m a'' h'') →
        a' = sdSymLearnedLin Q_hat Q_dot lam_l lam_q m ∧
          h' = sdSymLearnedQuad Q_hat Q_dot lam_l lam_q m := by
  have hgen := row_tikhonov_unique_gen Q_hat Q_dot (symKhatriRaoSelf Q_hat) hlam_l hlam_q m
  dsimp only at hgen
  let D := sdSymDesignMatrix Q_hat
  let w : Fin r ⊕ SymPair r → ℝ := Sum.elim (fun _ ↦ lam_l) (fun _ ↦ lam_q)
  have hcol : ∀ idx : Fin r ⊕ SymPair r, (sdSymNormalSol Q_hat Q_dot lam_l lam_q) idx m =
      ((Dᵀ * D + Matrix.diagonal w)⁻¹ *ᵥ (Dᵀ *ᵥ Q_dot m)) idx := fun idx ↦ by
    rw [Matrix.mulVec_mulVec]
    simp [sdSymNormalSol, D, sdSymPenaltyMatrix, w, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hcol_inl : sdSymLearnedLin Q_hat Q_dot lam_l lam_q m =
      fun j ↦ ((Dᵀ * D + Matrix.diagonal w)⁻¹ *ᵥ (Dᵀ *ᵥ Q_dot m)) (.inl j) :=
    funext fun j ↦ hcol (.inl j)
  have hcol_inr : sdSymLearnedQuad Q_hat Q_dot lam_l lam_q m =
      fun p ↦ ((Dᵀ * D + Matrix.diagonal w)⁻¹ *ᵥ (Dᵀ *ᵥ Q_dot m)) (.inr p) :=
    funext fun p ↦ hcol (.inr p)
  rw [hcol_inl, hcol_inr]; exact hgen

/-- **Global Existence and Uniqueness (`∃!`) for Non-Redundant Single-Domain OpInf.** -/
theorem existsUnique_minimizer_sdSymOpInfObjective {r n_t : ℕ}
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) {lam_l lam_q : ℝ}
    (hlam_l : 0 < lam_l) (hlam_q : 0 < lam_q) :
    ∃! p : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (SymPair r) ℝ,
      ∀ p' : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (SymPair r) ℝ,
        sdSymOpInfObjective Q_hat Q_dot lam_l lam_q p.1 p.2 ≤
          sdSymOpInfObjective Q_hat Q_dot lam_l lam_q p'.1 p'.2 := by
  let A_star := sdSymLearnedLin Q_hat Q_dot lam_l lam_q
  let H_star := sdSymLearnedQuad Q_hat Q_dot lam_l lam_q
  refine ⟨(A_star, H_star), fun ⟨A', H'⟩ ↦
    (minimizer_sdSymOpInfObjective_iff_forall_row Q_hat Q_dot lam_l lam_q A_star H_star).mpr
      (fun m ↦ (isUniqueMinimizer_sdSymLearned_row Q_hat Q_dot hlam_l hlam_q m).1) A' H', ?_⟩
  rintro ⟨A', H'⟩ hopt
  have hrows := (minimizer_sdSymOpInfObjective_iff_forall_row Q_hat Q_dot lam_l lam_q A' H').mp
    (fun A'' H'' ↦ hopt (A'', H''))
  have hEq := fun m ↦
    (isUniqueMinimizer_sdSymLearned_row Q_hat Q_dot hlam_l hlam_q m).2 (A' m) (H' m) (hrows m)
  exact Prod.ext (funext fun m ↦ (hEq m).1) (funext fun m ↦ (hEq m).2)

/-- **Global Existence and Uniqueness (`∃!`) for Positive-Regularized Full OpInf.** -/
theorem existsUnique_minimizer_sdOpInfObjective {r n_t : ℕ}
    (Q_hat Q_dot : Matrix (Fin r) (Fin n_t) ℝ) {lam_l lam_q : ℝ}
    (hlam_l : 0 < lam_l) (hlam_q : 0 < lam_q) :
    ∃! p : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r × Fin r) ℝ,
      ∀ p' : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r × Fin r) ℝ,
        sdOpInfObjective Q_hat Q_dot lam_l lam_q p.1 p.2 ≤
          sdOpInfObjective Q_hat Q_dot lam_l lam_q p'.1 p'.2 := by
  let D : Matrix (Fin n_t) (Fin r ⊕ (Fin r × Fin r)) ℝ :=
    fun k idx ↦ Sum.elim (fun j ↦ Q_hat j k) (fun q ↦ khatriRaoSelf Q_hat q k) idx
  let w : Fin r ⊕ (Fin r × Fin r) → ℝ := Sum.elim (fun _ ↦ lam_l) (fun _ ↦ lam_q)
  let x_row (m : Fin r) := (Dᵀ * D + Matrix.diagonal w)⁻¹ *ᵥ (Dᵀ *ᵥ Q_dot m)
  let A_star : Matrix (Fin r) (Fin r) ℝ := fun m j ↦ x_row m (.inl j)
  let H_star : Matrix (Fin r) (Fin r × Fin r) ℝ := fun m q ↦ x_row m (.inr q)
  have hrow := fun m ↦ row_tikhonov_unique_gen Q_hat Q_dot (khatriRaoSelf Q_hat) hlam_l hlam_q m
  refine ⟨(A_star, H_star), fun ⟨A', H'⟩ ↦
    (minimizer_sdOpInfObjective_iff_forall_row Q_hat Q_dot lam_l lam_q A_star H_star).mpr
      (fun m ↦ (hrow m).1) A' H', ?_⟩
  rintro ⟨A', H'⟩ hopt
  have hrows := (minimizer_sdOpInfObjective_iff_forall_row Q_hat Q_dot lam_l lam_q A' H').mp
    (fun A'' H'' ↦ hopt (A'', H''))
  have hEq := fun m ↦ (hrow m).2 (A' m) (H' m) (hrows m)
  exact Prod.ext (funext fun m ↦ (hEq m).1) (funext fun m ↦ (hEq m).2)

/-- Number of unknown operator entries `r + r * (r + 1) / 2` learned per decoupled row. -/
def sdRowCoeffCount (r : ℕ) : ℕ := r + r * (r + 1) / 2

/-- Definitional formula for `sdRowCoeffCount`. -/
theorem sdRowCoeffCount_def (r : ℕ) : sdRowCoeffCount r = r + r * (r + 1) / 2 := rfl

/-- Twice `sdRowCoeffCount r` equals `r * (r + 3)`. -/
theorem two_mul_sdRowCoeffCount (r : ℕ) : 2 * sdRowCoeffCount r = r * (r + 3) := by
  have := two_mul_card_symPair r; rw [sdRowCoeffCount_def, ← card_symPair]; linarith

/-- Cardinality of `Fin r ⊕ SymPair r` equals `sdRowCoeffCount r`. -/
@[grind =] theorem card_sum_fin_symPair (r : ℕ) :
    Fintype.card (Fin r ⊕ SymPair r) = sdRowCoeffCount r := by simp [sdRowCoeffCount]

/-- Row-vs-column non-underdetermined bound `sdRowCoeffCount r ≤ n_samples`. -/
theorem sdRowCoeffCount_le_iff_card_le (r n_samples : ℕ) :
    Fintype.card (Fin r ⊕ SymPair r) ≤ Fintype.card (Fin n_samples) ↔
      sdRowCoeffCount r ≤ n_samples := by simp [sdRowCoeffCount]

/-- Full column rank of `D : Matrix (Fin n_samples) (Fin r ⊕ SymPair r) ℝ` implies
`sdRowCoeffCount r ≤ n_samples`. -/
theorem sdRowCoeffCount_le_of_injective {r n_samples : ℕ}
    {D : Matrix (Fin n_samples) (Fin r ⊕ SymPair r) ℝ}
    (hinj : Function.Injective D.mulVecLin) : sdRowCoeffCount r ≤ n_samples := by
  simpa [sdRowCoeffCount] using LinearMap.finrank_le_finrank_of_injective hinj

/-- **Sharp Full-Column-Rank Characterization of `sdSymDesignMatrix`:** A reduced snapshot matrix
`Q_hat ∈ ℝ^{r × n_samples}` whose symmetric OpInf design matrix `sdSymDesignMatrix Q_hat` has full
column rank (`Function.Injective (sdSymDesignMatrix Q_hat).mulVecLin`) exists if and only if
`sdRowCoeffCount r ≤ n_samples`. -/
theorem exists_injective_sdSymDesignMatrix_iff (r n_samples : ℕ) :
    (∃ Q_hat : Matrix (Fin r) (Fin n_samples) ℝ,
      Function.Injective (sdSymDesignMatrix Q_hat).mulVecLin) ↔
      sdRowCoeffCount r ≤ n_samples := by
  refine ⟨fun ⟨_, hinj⟩ ↦ sdRowCoeffCount_le_of_injective hinj, fun hle ↦ ?_⟩
  have hcard : Fintype.card (Fin r ⊕ SymPair r) ≤ n_samples := by rwa [card_sum_fin_symPair]
  let emb : Fin r ⊕ SymPair r → Fin n_samples :=
    fun idx ↦ Fin.castLE hcard (Fintype.equivFin (Fin r ⊕ SymPair r) idx)
  have hemb : Function.Injective emb :=
    (Fin.castLE_injective hcard).comp (Fintype.equivFin _).injective
  let probe : Fin r ⊕ SymPair r → (Fin r → ℝ)
    | .inl a => -Pi.single a 1
    | .inr s => if s.1.1 = s.1.2 then Pi.single s.1.1 1 else Pi.single s.1.1 1 + Pi.single s.1.2 1
  let Q_hat : Matrix (Fin r) (Fin n_samples) ℝ :=
    fun j k ↦ Function.extend emb (fun idx ↦ probe idx j) 0 k
  refine ⟨Q_hat, fun x y hxy ↦ sub_eq_zero.mp ?_⟩
  set z := x - y
  let a : Fin r → ℝ := fun j ↦ z (.inl j); let d : SymPair r → ℝ := fun s ↦ z (.inr s)
  have heval : ∀ idx, a ⬝ᵥ probe idx + d ⬝ᵥ symQuadVec (probe idx) = 0 := fun idx ↦ by
    have hk : (sdSymDesignMatrix Q_hat *ᵥ z) (emb idx) = 0 := by
      simpa [z, Matrix.mulVecLin_apply, Matrix.mulVec_sub] using
        sub_eq_zero.mpr (congrFun hxy (emb idx))
    have hcol : ∀ j, Q_hat j (emb idx) = probe idx j :=
      fun j ↦ hemb.extend_apply (fun idx ↦ probe idx j) 0 idx
    simpa [Matrix.mulVec, dotProduct, sdSymDesignMatrix, symKhatriRaoSelf, symQuadVec, a, d, hcol,
      mul_comm] using hk
  have hlin : ∀ i : Fin r, a i = 0 ∧ d ⬝ᵥ symQuadVec (Pi.single i 1) = 0 := fun i ↦ by
    have hn := heval (.inl i); have hp := heval (.inr ⟨(i, i), le_rfl⟩)
    simp only [probe, ↓reduceIte, dotProduct_neg, dotProduct_single, mul_one, symQuadVec_neg]
      at hn hp
    exact ⟨by linarith, by linarith⟩
  have ha : a = 0 := funext fun i ↦ (hlin i).1
  have hd : d = 0 := symPair_vec_eq_zero_of_basis (fun i ↦ (hlin i).2) fun i j hij ↦ by
    simpa [probe, hij.ne, ha] using heval (.inr ⟨(i, j), hij.le⟩)
  exact funext fun | .inl j => congrFun ha j | .inr s => congrFun hd s

/-! ### Concrete non-degenerate intended-domain witness (`r = 2, n = 4, n_t = 4`) -/

/-- Normalized `4 × 4` symmetric Hadamard orthogonal matrix. -/
noncomputable def hadamardFour : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • Matrix.of
    ![![(1 : ℝ), 1, 1, 1], ![(1 : ℝ), -1, 1, -1], ![(1 : ℝ), 1, -1, -1], ![(1 : ℝ), -1, -1, 1]]

/-- Definitional formula for `hadamardFour`. -/
theorem hadamardFour_def :
    hadamardFour = (1 / 2 : ℝ) • Matrix.of
      ![![(1 : ℝ), 1, 1, 1], ![(1 : ℝ), -1, 1, -1], ![(1 : ℝ), 1, -1, -1],
        ![(1 : ℝ), -1, -1, 1]] := rfl

/-- `hadamardFour` has orthonormal columns (`hadamardFourᵀ * hadamardFour = 1`). -/
theorem transpose_hadamardFour_mul_self : hadamardFourᵀ * hadamardFour = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hadamardFour, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Singular values `![8, 4, 0, 0]` of the `4 × 4` rank-`2` benchmark snapshot matrix. -/
def benchmarkSingularVals : Fin 4 → ℝ := ![8, 4, 0, 0]

/-- Definitional formula for `benchmarkSingularVals`. -/
theorem benchmarkSingularVals_def : benchmarkSingularVals = ![8, 4, 0, 0] := rfl

/-- Explicit non-diagonal rank-`2` `4 × 4` snapshot matrix. -/
noncomputable def benchmarkSnapshots : Matrix (Fin 4) (Fin 4) ℝ :=
  hadamardFour * Matrix.diagonal benchmarkSingularVals * hadamardFourᵀ

/-- Definitional formula for `benchmarkSnapshots`. -/
theorem benchmarkSnapshots_def :
    benchmarkSnapshots = hadamardFour * Matrix.diagonal benchmarkSingularVals * hadamardFourᵀ := rfl

/-- Explicit `2`-column POD basis of `benchmarkSnapshots`. -/
noncomputable def benchmarkPodBasis : Matrix (Fin 4) (Fin 2) ℝ :=
  podBasis hadamardFour (by decide : 2 ≤ 4)

/-- Definitional formula for `benchmarkPodBasis`. -/
theorem benchmarkPodBasis_def : benchmarkPodBasis = podBasis hadamardFour (by decide : 2 ≤ 4) := rfl

/-- Projected `2 × 4` reduced snapshot matrix for `benchmarkSnapshots`. -/
noncomputable def benchmarkReducedSnapshots : Matrix (Fin 2) (Fin 4) ℝ :=
  projectSnapshots benchmarkPodBasis benchmarkSnapshots

/-- Definitional formula for `benchmarkReducedSnapshots`. -/
theorem benchmarkReducedSnapshots_def :
    benchmarkReducedSnapshots = projectSnapshots benchmarkPodBasis benchmarkSnapshots := rfl

/-- `(hadamardFour, ![8, 4, 0, 0], hadamardFour)` is a valid `IsThinSVD` of `benchmarkSnapshots`. -/
theorem isThinSVD_benchmarkSnapshots :
    IsThinSVD benchmarkSnapshots hadamardFour benchmarkSingularVals hadamardFour := by
  refine ⟨transpose_hadamardFour_mul_self, transpose_hadamardFour_mul_self, ?_, ?_, rfl⟩
  · intro j; fin_cases j <;> simp [benchmarkSingularVals]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [benchmarkSingularVals]

/-- `benchmarkSnapshots` has exact matrix rank `2`. -/
theorem rank_benchmarkSnapshots : benchmarkSnapshots.rank = 2 := by
  open scoped Matrix.Norms.Frobenius in
  have htail := isThinSVD_benchmarkSnapshots.frobenius_norm_sub_podBasis_projectSnapshots_sq
    (by decide : 2 ≤ 4)
  have htail0 : ∑ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ 2 ≤ (j : ℕ)),
      (benchmarkSingularVals j) ^ 2 = 0 := by
    rw [Finset.sum_filter, Fin.sum_univ_four]; simp [benchmarkSingularVals]
  rw [htail0] at htail
  have hrec : benchmarkSnapshots = podBasis hadamardFour (by decide : 2 ≤ 4) *
      projectSnapshots (podBasis hadamardFour (by decide : 2 ≤ 4)) benchmarkSnapshots :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp htail))
  have hle : benchmarkSnapshots.rank ≤ 2 := by
    rw [hrec]; exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_width _).trans (by simp))
  have hge : 2 ≤ benchmarkSnapshots.rank := by
    by_contra hlt
    have hσ0 : (Matrix.toEuclideanLin benchmarkSnapshots).singularValues ((1 : Fin 4) : ℕ) = 0 := by
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
        ← Matrix.rank_eq_finrank_range_toEuclideanLin]; omega
    rw [← isThinSVD_benchmarkSnapshots.singularValues_eq 1] at hσ0
    norm_num [benchmarkSingularVals] at hσ0
  exact le_antisymm hle hge

/-- Summary theorem on the `r = 2, n = 4, n_t = 4` benchmark: column-orthonormal `2`-mode POD
basis, exact captured energy `80`, zero `r = 2` tail residual, non-uniqueness of unregularized full
`H_hat`, and unique positive-regularization minimizers. -/
theorem benchmarkSnapshots_opInf_summary (Q_dot : Matrix (Fin 2) (Fin 4) ℝ) :
    benchmarkPodBasisᵀ * benchmarkPodBasis = 1 ∧
      (open scoped Matrix.Norms.Frobenius in ‖benchmarkReducedSnapshots‖ ^ 2 = 80) ∧
      (open scoped Matrix.Norms.Frobenius in
        ‖benchmarkSnapshots - benchmarkPodBasis * benchmarkReducedSnapshots‖ ^ 2 = 0) ∧
      (¬ ∃! p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2 × Fin 2) ℝ,
          ∀ p' : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2 × Fin 2) ℝ,
            sdOpInfObjective benchmarkReducedSnapshots Q_dot 1 0 p.1 p.2 ≤
              sdOpInfObjective benchmarkReducedSnapshots Q_dot 1 0 p'.1 p'.2) ∧
      (∃! p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (SymPair 2) ℝ,
          ∀ p' : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (SymPair 2) ℝ,
            sdSymOpInfObjective benchmarkReducedSnapshots Q_dot 1 1 p.1 p.2 ≤
              sdSymOpInfObjective benchmarkReducedSnapshots Q_dot 1 1 p'.1 p'.2) ∧
      (∃! p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2 × Fin 2) ℝ,
          ∀ p' : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2 × Fin 2) ℝ,
            sdOpInfObjective benchmarkReducedSnapshots Q_dot 1 1 p.1 p.2 ≤
              sdOpInfObjective benchmarkReducedSnapshots Q_dot 1 1 p'.1 p'.2) := by
  refine ⟨transpose_podBasis_mul_self transpose_hadamardFour_mul_self (by decide), ?_, ?_,
    not_existsUnique_minimizer_sdOpInfObjective_zero (by decide) benchmarkReducedSnapshots Q_dot 1,
    existsUnique_minimizer_sdSymOpInfObjective benchmarkReducedSnapshots Q_dot
      zero_lt_one zero_lt_one,
    existsUnique_minimizer_sdOpInfObjective benchmarkReducedSnapshots Q_dot
      zero_lt_one zero_lt_one⟩
  · open scoped Matrix.Norms.Frobenius in
    rw [benchmarkReducedSnapshots_def, benchmarkPodBasis_def,
      isThinSVD_benchmarkSnapshots.frobenius_norm_projectSnapshots_sq (by decide : 2 ≤ 4),
      Fin.sum_univ_two]; norm_num [benchmarkSingularVals]
  · open scoped Matrix.Norms.Frobenius in
    rw [benchmarkReducedSnapshots_def, benchmarkPodBasis_def,
      isThinSVD_benchmarkSnapshots.frobenius_norm_sub_podBasis_projectSnapshots_sq
        (by decide : 2 ≤ 4),
      Finset.sum_filter, Fin.sum_univ_four]; simp [benchmarkSingularVals]

end Papers.arxiv_2311_00883
