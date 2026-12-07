module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike R Jeffrey, "Elementary catastrophes
   underlying bifurcations of vector fields and PDEs", arXiv:2310.14818,
   https://arxiv.org/abs/2310.14818v2, DOI: https://doi.org/10.1088/1361-6544/ad5637. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.RowReplacement
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Underlying Catastrophes: Core Definitions and Jacobian Infrastructure

This module formalizes Sections `\label{sec:intro}` and `\label{sec:bg}` of Mike R. Jeffrey,
*Elementary catastrophes underlying bifurcations of vector fields and PDEs* (`arXiv:2310.14818v2`),
establishing the coordinate-Jacobian, $\mathcal{B}$-determinant, $\mathcal{G}$-determinant,
subrank, and underlying catastrophe definitions for smooth vector fields and parametrized families
on $\mathbb{R}^n$, together with evaluation, smoothness, and locality APIs under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2310_14818.jacobianMap`, `Papers.arxiv_2310_14818.jacobianMap_def`,
  `Papers.arxiv_2310_14818.jacobianMap_apply`,
  `Papers.arxiv_2310_14818.jacobianMap_congr_of_eventuallyEq`,
  `Papers.arxiv_2310_14818.toLin'_jacobianMap`,
  `Papers.arxiv_2310_14818.isInvertible_fderiv_iff_det_jacobianMap_ne_zero`,
  `Papers.arxiv_2310_14818.jacobianMap_updateRow`,
  `Papers.arxiv_2310_14818.contDiffAt_jacobianMap_entry`,
  `Papers.arxiv_2310_14818.differentiableAt_jacobianMap_entry`,
  `Papers.arxiv_2310_14818.contDiffAt_matrix_det`,
  `Papers.arxiv_2310_14818.differentiableAt_matrix_det`: coordinate Jacobian matrices via
  Fréchet derivatives, row-replacement formulas, and local $C^k$ regularity propagation.
* `Papers.arxiv_2310_14818.bDetSeq`, `Papers.arxiv_2310_14818.bDetSeq_def`,
  `Papers.arxiv_2310_14818.bDetSeq_zero`, `Papers.arxiv_2310_14818.bDetSeq_succ`,
  `Papers.arxiv_2310_14818.bDetSeq_succ_eq_updateRow`,
  `Papers.arxiv_2310_14818.bDetSeq_succ_eq_dotProduct_adjugate`,
  `Papers.arxiv_2310_14818.bDetSeq_congr_of_eventuallyEq`,
  `Papers.arxiv_2310_14818.contDiffAt_bDetSeq`,
  `Papers.arxiv_2310_14818.differentiableAt_bDetSeq`, `Papers.arxiv_2310_14818.bDet`,
  `Papers.arxiv_2310_14818.bDet_def`, `Papers.arxiv_2310_14818.bDet_zero`,
  `Papers.arxiv_2310_14818.bDet_one`, `Papers.arxiv_2310_14818.bDet_succ_eq_bDetSeq_zero`,
  `Papers.arxiv_2310_14818.bDet_succ`, `Papers.arxiv_2310_14818.bDet_succ_eq_updateRow`,
  `Papers.arxiv_2310_14818.bDet_succ_eq_dotProduct_adjugate`,
  `Papers.arxiv_2310_14818.bDet_congr_of_eventuallyEq`,
  `Papers.arxiv_2310_14818.contDiffAt_bDet`,
  `Papers.arxiv_2310_14818.differentiableAt_bDet`: the $\mathcal{B}$-determinants
  $\mathcal{B}_{i, K(i-1)}$ and $\mathcal{B}_i$ with adjugate-pairing formulas, locality, and
  $C^k$ regularity.
* `Papers.arxiv_2310_14818.paramSlice`, `Papers.arxiv_2310_14818.sumProdCLE`,
  `Papers.arxiv_2310_14818.augSystem`, `Papers.arxiv_2310_14818.gDetSeq`,
  `Papers.arxiv_2310_14818.gDet`, `Papers.arxiv_2310_14818.contDiffAt_bDetSeq_param`,
  `Papers.arxiv_2310_14818.contDiffAt_bDet_param`,
  `Papers.arxiv_2310_14818.contDiffAt_augSystem`,
  `Papers.arxiv_2310_14818.differentiableAt_augSystem`,
  `Papers.arxiv_2310_14818.isInvertible_fderiv_augSystem_of_gDetSeq_ne_zero`: parameter slices,
  augmented systems $(\mathbf{F}, \mathcal{B}_1, \mathcal{B}_{2,k_1}, \dots,
  \mathcal{B}_{r,K(r-1)})$, the extended determinants $\mathcal{G}_{r, K(r-1)}$ and
  $\mathcal{G}_r$, and Fréchet invertibility from $\mathcal{G}_{r, K(r-1)} \neq 0$.
* `Papers.arxiv_2310_14818.subrank`, `Papers.arxiv_2310_14818.subrank_congr_of_eventuallyEq`,
  `Papers.arxiv_2310_14818.HasFullSubrankAt`,
  `Papers.arxiv_2310_14818.IsUnderlyingCatastropheAt`,
  `Papers.arxiv_2310_14818.IsFullUnderlyingCatastropheAt`: subrank bridged directly to
  `Matrix.minRowDeletionRank` and the underlying catastrophe / fullness predicates.

## Source correspondence

* `BG-TB-unifiedR.tex` (`arXiv:2310.14818v2`):
  - Section `\label{sec:intro}`.
  - Section `\label{sec:bg}`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Topology
open scoped ContDiff

namespace Papers.arxiv_2310_14818

/-! ### 1. Coordinate Jacobian matrices and local regularity -/

section Jacobian

/-- The coordinate Jacobian matrix `(\partial F_i / \partial x_j)(x)` of a map
`F : (κ → ℝ) → (ι → ℝ)` with respect to the standard basis vectors `Pi.single j 1`. -/
noncomputable def jacobianMap {ι κ : Type*} [DecidableEq κ]
    (F : (κ → ℝ) → (ι → ℝ)) (x : κ → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ F y i) x (Pi.single j 1)

/-- Definitional equation for `Papers.arxiv_2310_14818.jacobianMap`. -/
theorem jacobianMap_def {ι κ : Type*} [DecidableEq κ]
    (F : (κ → ℝ) → (ι → ℝ)) (x : κ → ℝ) :
    jacobianMap F x = Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ F y i) x (Pi.single j 1) :=
  by rfl

/-- Evaluation formula for entries of `Papers.arxiv_2310_14818.jacobianMap`. -/
@[simp, grind =]
theorem jacobianMap_apply {ι κ : Type*} [DecidableEq κ]
    (F : (κ → ℝ) → (ι → ℝ)) (x : κ → ℝ) (i : ι) (j : κ) :
    jacobianMap F x i j = fderiv ℝ (fun y ↦ F y i) x (Pi.single j 1) :=
  by rfl

/-- Coordinate Jacobian matrices depend only on the local germ of `F` near `x`. -/
theorem jacobianMap_congr_of_eventuallyEq {ι κ : Type*} [DecidableEq κ]
    {F G : (κ → ℝ) → (ι → ℝ)} {x : κ → ℝ} (h : F =ᶠ[𝓝 x] G) :
    jacobianMap F x = jacobianMap G x := by
  ext i j
  rw [jacobianMap_apply, jacobianMap_apply]
  have hi : (fun y ↦ F y i) =ᶠ[𝓝 x] (fun y ↦ G y i) := h.mono fun y hy ↦ congrFun hy i
  rw [hi.fderiv_eq]

/-- At a point of differentiability, `Matrix.toLin' (jacobianMap F x)` agrees with the Fréchet
derivative `fderiv ℝ F x` as an `ℝ`-linear map. -/
theorem toLin'_jacobianMap {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {F : (κ → ℝ) → (ι → ℝ)} {x : κ → ℝ} (hF : DifferentiableAt ℝ F x) :
    Matrix.toLin' (jacobianMap F x) = (fderiv ℝ F x : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)) := by
  apply (Pi.basisFun ℝ κ).ext
  intro j
  ext i
  have hchain : fderiv ℝ (fun y ↦ F y i) x =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp (fderiv ℝ F x) :=
    (hasFDerivAt_pi'.mp hF.hasFDerivAt i).fderiv
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, jacobianMap_apply, hchain,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_coe, Pi.basisFun_apply]
  rw [Finset.sum_eq_single j]
  · simp [Pi.single_eq_same]
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- For a square differentiable map `F : (ι → ℝ) → (ι → ℝ)`, invertibility of `fderiv ℝ F x` is
equivalent to nonvanishing of `(jacobianMap F x).det`. -/
theorem isInvertible_fderiv_iff_det_jacobianMap_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} (hF : DifferentiableAt ℝ F x) :
    (fderiv ℝ F x).IsInvertible ↔ (jacobianMap F x).det ≠ 0 := by
  have hdet : LinearMap.det (fderiv ℝ F x : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) = (jacobianMap F x).det := by
    rw [← toLin'_jacobianMap hF, LinearMap.det_toLin']
  constructor
  · rintro ⟨e, he⟩ h0
    have hmul : (e : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)).comp (e.symm : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) =
        LinearMap.id := by
      ext v; simp
    have h1 : LinearMap.det (e : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) *
        LinearMap.det (e.symm : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) = 1 := by
      rw [← LinearMap.det_comp, hmul, LinearMap.det_id]
    rw [← hdet, ← he] at h0
    have hdet_e : LinearMap.det (e : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) = 0 := h0
    rw [hdet_e, zero_mul] at h1
    exact zero_ne_one h1
  · intro h0
    have hdet' : LinearMap.det (fderiv ℝ F x : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) ≠ 0 := by
      rwa [hdet]
    refine ⟨((fderiv ℝ F x : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)).equivOfDetNeZero hdet').toContinuousLinearEquiv,
      ?_⟩
    ext v
    simp [LinearEquiv.toContinuousLinearEquiv]

/-- Replacing row `k` of `F` with a scalar function `V` replaces row `k` of `jacobianMap F x`
with the gradient row of `V` at `x`. -/
theorem jacobianMap_updateRow {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {F : (κ → ℝ) → (ι → ℝ)} {V : (κ → ℝ) → ℝ} {x : κ → ℝ} (k : ι) :
    jacobianMap (fun y ↦ Function.update (F y) k (V y)) x =
      (jacobianMap F x).updateRow k (fun j ↦ fderiv ℝ V x (Pi.single j 1)) := by
  ext i j
  by_cases hi : i = k
  · subst hi
    simp [jacobianMap_apply, Function.update_self]
  · simp [jacobianMap_apply, Function.update_of_ne hi, Matrix.updateRow_ne hi]

/-- Each entry of `jacobianMap F` is `C^k` at `x` whenever `F` is `C^{k + 1}` at `x`. -/
theorem contDiffAt_jacobianMap_entry {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {F : (κ → ℝ) → (ι → ℝ)} {x : κ → ℝ} {k N : WithTop ℕ∞} (hk : k + 1 ≤ N)
    (hF : ContDiffAt ℝ N F x) (i : ι) (j : κ) :
    ContDiffAt ℝ k (fun y ↦ jacobianMap F y i j) x := by
  have hFi : ContDiffAt ℝ N (fun y ↦ F y i) x := (contDiffAt_pi.mp hF) i
  have hfd : ContDiffAt ℝ k (fderiv ℝ (fun y ↦ F y i)) x := hFi.fderiv_right hk
  exact hfd.clm_apply contDiffAt_const

/-- Each entry of `jacobianMap F` is differentiable at `x` whenever `F` is `C^2` at `x`. -/
theorem differentiableAt_jacobianMap_entry {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {F : (κ → ℝ) → (ι → ℝ)} {x : κ → ℝ} (hF : ContDiffAt ℝ 2 F x) (i : ι) (j : κ) :
    DifferentiableAt ℝ (fun y ↦ jacobianMap F y i j) x :=
  (contDiffAt_jacobianMap_entry (k := 1) (N := 2) le_rfl hF i j).differentiableAt one_ne_zero

/-- The determinant of a matrix-valued map whose entries are `C^k` at `x` is `C^k` at `x`. -/
theorem contDiffAt_matrix_det {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℝ} {x : E} {k : WithTop ℕ∞}
    (hM : ∀ i j, ContDiffAt ℝ k (fun y ↦ M y i j) x) :
    ContDiffAt ℝ k (fun y ↦ (M y).det) x := by
  simp_rw [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ hM _ _)

/-- The determinant of a matrix-valued map whose entries are differentiable at `x` is
differentiable at `x`. -/
theorem differentiableAt_matrix_det {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℝ} {x : E}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x) :
    DifferentiableAt ℝ (fun y ↦ (M y).det) x := by
  simp_rw [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ ↦
    ((HasFDerivAt.finsetProd fun i _ ↦ (hM (σ i) i).hasFDerivAt).differentiableAt).const_mul _

end Jacobian

/-! ### 2. The `\mathcal{B}`-determinants `\mathcal{B}_{i, K(i-1)}` and `\mathcal{B}_i` -/

section BDeterminants

/-- Iterative `\mathcal{B}`-determinant `\mathcal{B}_{m+1, K(m)}` of `F : (Fin n → ℝ) → (Fin n → ℝ)`
indexed by replacement tuple `K : Fin m → Fin n`: `m = 0` gives `\det \nabla F`, and `m + 1`
replaces row `K (Fin.last m)` by `\nabla \mathcal{B}_{m, \mathrm{init}(K)}`. -/
noncomputable def bDetSeq {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) :
    ∀ {m : ℕ}, (Fin m → Fin n) → (Fin n → ℝ) → ℝ
  | 0, _, x => (jacobianMap F x).det
  | m + 1, K, x =>
    (jacobianMap
      (fun y ↦ Function.update (F y) (K (Fin.last m)) (bDetSeq F (Fin.init K) y)) x).det

/-- Definitional equation for `Papers.arxiv_2310_14818.bDetSeq`. -/
theorem bDetSeq_def {n m : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (K : Fin m → Fin n)
    (x : Fin n → ℝ) :
    bDetSeq F K x = match m, K with
      | 0, _ => (jacobianMap F x).det
      | m' + 1, K' =>
        (jacobianMap (fun y ↦ Function.update (F y) (K' (Fin.last m'))
          (bDetSeq F (Fin.init K') y)) x).det := by
  cases m <;> rfl

/-- Base case `m = 0` (`\mathcal{B}_{1, K(0)} = \det \nabla F`). -/
@[simp, grind =]
theorem bDetSeq_zero {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (K : Fin 0 → Fin n)
    (x : Fin n → ℝ) :
    bDetSeq F K x = (jacobianMap F x).det := by rfl

/-- Inductive step for `Papers.arxiv_2310_14818.bDetSeq`. -/
theorem bDetSeq_succ {n m : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (K : Fin (m + 1) → Fin n)
    (x : Fin n → ℝ) :
    bDetSeq F K x =
      (jacobianMap (fun y ↦ Function.update (F y) (K (Fin.last m))
        (bDetSeq F (Fin.init K) y)) x).det := by rfl

/-- Row-replacement matrix expression for `Papers.arxiv_2310_14818.bDetSeq` at step `m + 1`. -/
theorem bDetSeq_succ_eq_updateRow {n m : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (K : Fin (m + 1) → Fin n) (x : Fin n → ℝ) :
    bDetSeq F K x =
      ((jacobianMap F x).updateRow (K (Fin.last m))
        (fun j ↦ fderiv ℝ (bDetSeq F (Fin.init K)) x (Pi.single j 1))).det := by
  rw [bDetSeq_succ, jacobianMap_updateRow]

/-- Adjugate-column dot product expression for `Papers.arxiv_2310_14818.bDetSeq` at step
`m + 1`. -/
theorem bDetSeq_succ_eq_dotProduct_adjugate {n m : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (K : Fin (m + 1) → Fin n) (x : Fin n → ℝ) :
    bDetSeq F K x =
      (fun i ↦ (jacobianMap F x).adjugate i (K (Fin.last m))) ⬝ᵥ
        (fun j ↦ fderiv ℝ (bDetSeq F (Fin.init K)) x (Pi.single j 1)) := by
  rw [bDetSeq_succ_eq_updateRow, Matrix.det_updateRow_eq_dotProduct_adjugate_col]

/-- `Papers.arxiv_2310_14818.bDetSeq` depends only on the local germ of `F` near `x`. -/
theorem bDetSeq_congr_of_eventuallyEq {n : ℕ} :
    ∀ {m : ℕ} {F G : (Fin n → ℝ) → (Fin n → ℝ)} {K : Fin m → Fin n} {x : Fin n → ℝ},
      F =ᶠ[𝓝 x] G → bDetSeq F K =ᶠ[𝓝 x] bDetSeq G K
  | 0, F, G, K, x, h => by
    obtain ⟨U, hFG, hU, hxU⟩ := eventually_nhds_iff.mp h
    refine eventually_nhds_iff.mpr ⟨U, fun y hy ↦ ?_, hU, hxU⟩
    have hy_eq : F =ᶠ[𝓝 y] G := eventually_nhds_iff.mpr ⟨U, hFG, hU, hy⟩
    simp only [bDetSeq_zero]
    rw [jacobianMap_congr_of_eventuallyEq hy_eq]
  | m + 1, F, G, K, x, h => by
    have ih := bDetSeq_congr_of_eventuallyEq (m := m) (K := Fin.init K) h
    have hupd :
        (fun y ↦ Function.update (F y) (K (Fin.last m)) (bDetSeq F (Fin.init K) y)) =ᶠ[𝓝 x]
          (fun y ↦ Function.update (G y) (K (Fin.last m)) (bDetSeq G (Fin.init K) y)) := by
      filter_upwards [h, ih] with y hy1 hy2
      rw [hy1, hy2]
    obtain ⟨U, hUpd, hU, hxU⟩ := eventually_nhds_iff.mp hupd
    refine eventually_nhds_iff.mpr ⟨U, fun y hy ↦ ?_, hU, hxU⟩
    have hy_eq :
        (fun z ↦ Function.update (F z) (K (Fin.last m)) (bDetSeq F (Fin.init K) z)) =ᶠ[𝓝 y]
          (fun z ↦ Function.update (G z) (K (Fin.last m)) (bDetSeq G (Fin.init K) z)) :=
      eventually_nhds_iff.mpr ⟨U, hUpd, hU, hy⟩
    simp only [bDetSeq_succ]
    rw [jacobianMap_congr_of_eventuallyEq hy_eq]

/-- Local `C^k` regularity propagation for `Papers.arxiv_2310_14818.bDetSeq`. -/
theorem contDiffAt_bDetSeq {n : ℕ} :
    ∀ {m : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)} {K : Fin m → Fin n} {x : Fin n → ℝ}
      {k N : WithTop ℕ∞}, ((m + 1 : ℕ) : WithTop ℕ∞) + k ≤ N → ContDiffAt ℝ N F x →
      ContDiffAt ℝ k (bDetSeq F K) x
  | 0, F, K, x, k, N, hk, hF => by
    have hk1 : k + 1 ≤ N := by
      have : ((0 + 1 : ℕ) : WithTop ℕ∞) + k = k + 1 := by
        rw [zero_add, Nat.cast_one, add_comm]
      exact this ▸ hk
    have hdet : bDetSeq F K = fun y ↦ (jacobianMap F y).det := funext (bDetSeq_zero F K)
    rw [hdet]
    exact contDiffAt_matrix_det fun i j ↦ contDiffAt_jacobianMap_entry hk1 hF i j
  | m + 1, F, K, x, k, N, hk, hF => by
    have hle_init : ((m + 1 : ℕ) : WithTop ℕ∞) + (k + 1) ≤ N := by
      have : ((m + 1 : ℕ) : WithTop ℕ∞) + (k + 1) = ((m + 1 + 1 : ℕ) : WithTop ℕ∞) + k := by
        push_cast
        ac_rfl
      exact this ▸ hk
    have hinit : ContDiffAt ℝ (k + 1) (bDetSeq F (Fin.init K)) x :=
      contDiffAt_bDetSeq hle_init hF
    have hFk1 : ContDiffAt ℝ (k + 1) F x := by
      refine hF.of_le (le_trans ?_ hk)
      have h1le : ((1 : ℕ) : WithTop ℕ∞) ≤ ((m + 2 : ℕ) : WithTop ℕ∞) :=
        Nat.cast_le.mpr (Nat.le_add_left 1 (m + 1))
      rw [add_comm k 1, ← Nat.cast_one]
      exact add_le_add h1le le_rfl
    have hupd : ContDiffAt ℝ (k + 1)
        (fun y ↦ Function.update (F y) (K (Fin.last m)) (bDetSeq F (Fin.init K) y)) x := by
      rw [contDiffAt_pi]
      intro i
      by_cases hi : i = K (Fin.last m)
      · subst hi
        simpa [Function.update_self] using hinit
      · simpa [Function.update_of_ne hi] using (contDiffAt_pi.mp hFk1) i
    have hdet : bDetSeq F K = fun y ↦
        (jacobianMap (fun z ↦ Function.update (F z) (K (Fin.last m))
          (bDetSeq F (Fin.init K) z)) y).det :=
      funext (bDetSeq_succ F K)
    rw [hdet]
    exact contDiffAt_matrix_det fun i j ↦ contDiffAt_jacobianMap_entry le_rfl hupd i j

/-- Differentiability of `Papers.arxiv_2310_14818.bDetSeq` at `x` from `C^{m + 2}` regularity
of `F`. -/
theorem differentiableAt_bDetSeq {n m : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {K : Fin m → Fin n} {x : Fin n → ℝ} (hF : ContDiffAt ℝ ((m + 2 : ℕ) : WithTop ℕ∞) F x) :
    DifferentiableAt ℝ (bDetSeq F K) x := by
  have hle : ((m + 1 : ℕ) : WithTop ℕ∞) + 1 ≤ ((m + 2 : ℕ) : WithTop ℕ∞) := by
    norm_cast
  exact (contDiffAt_bDetSeq hle hF).differentiableAt one_ne_zero

/-- The canonical `\mathcal{B}`-determinant sequence `\mathcal{B}_0 = f_1`,
`\mathcal{B}_i = \det \nabla (\mathcal{B}_{i-1}, f_2, \dots, f_n)` for `[NeZero n]`. -/
noncomputable def bDet {n : ℕ} [NeZero n] (F : (Fin n → ℝ) → (Fin n → ℝ)) :
    ℕ → (Fin n → ℝ) → ℝ
  | 0, x => F x 0
  | m + 1, x => bDetSeq F (fun _ : Fin m ↦ 0) x

/-- Definitional equation for `Papers.arxiv_2310_14818.bDet`. -/
theorem bDet_def {n : ℕ} [NeZero n] (F : (Fin n → ℝ) → (Fin n → ℝ)) (i : ℕ) (x : Fin n → ℝ) :
    bDet F i x = match i with
      | 0 => F x 0
      | m + 1 => bDetSeq F (fun _ : Fin m ↦ 0) x := by
  cases i <;> rfl

/-- Evaluation at `i = 0`: `\mathcal{B}_0(x) = f_1(x)`. -/
@[simp, grind =]
theorem bDet_zero {n : ℕ} [NeZero n] (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    bDet F 0 x = F x 0 := by rfl

/-- Evaluation at `i = 1`: `\mathcal{B}_1(x) = \det \nabla F(x)`. -/
@[simp, grind =]
theorem bDet_one {n : ℕ} [NeZero n] (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    bDet F 1 x = (jacobianMap F x).det := by rfl

/-- Identification of `\mathcal{B}_{m + 1}` with `\mathcal{B}_{m + 1, 1 \dots 1}`. -/
theorem bDet_succ_eq_bDetSeq_zero {n : ℕ} [NeZero n] (F : (Fin n → ℝ) → (Fin n → ℝ)) (m : ℕ)
    (x : Fin n → ℝ) :
    bDet F (m + 1) x = bDetSeq F (fun _ : Fin m ↦ 0) x := by rfl

/-- Recursive Jacobian formula for `\mathcal{B}_{i + 1}` valid for all `i : ℕ`. -/
theorem bDet_succ {n : ℕ} [NeZero n] (F : (Fin n → ℝ) → (Fin n → ℝ)) (i : ℕ) (x : Fin n → ℝ) :
    bDet F (i + 1) x =
      (jacobianMap (fun y ↦ Function.update (F y) 0 (bDet F i y)) x).det := by
  cases i with
  | zero => simp [bDet_one, bDet_zero]
  | succ m =>
    rw [bDet_succ_eq_bDetSeq_zero, bDetSeq_succ]
    rfl

/-- Row-replacement matrix expression for `Papers.arxiv_2310_14818.bDet` at `i + 1`. -/
theorem bDet_succ_eq_updateRow {n : ℕ} [NeZero n] (F : (Fin n → ℝ) → (Fin n → ℝ)) (i : ℕ)
    (x : Fin n → ℝ) :
    bDet F (i + 1) x =
      ((jacobianMap F x).updateRow 0 (fun j ↦ fderiv ℝ (bDet F i) x (Pi.single j 1))).det := by
  rw [bDet_succ, jacobianMap_updateRow]

/-- Adjugate-column dot product expression for `Papers.arxiv_2310_14818.bDet` at `i + 1`. -/
theorem bDet_succ_eq_dotProduct_adjugate {n : ℕ} [NeZero n] (F : (Fin n → ℝ) → (Fin n → ℝ))
    (i : ℕ) (x : Fin n → ℝ) :
    bDet F (i + 1) x =
      (fun r ↦ (jacobianMap F x).adjugate r 0) ⬝ᵥ
        (fun j ↦ fderiv ℝ (bDet F i) x (Pi.single j 1)) := by
  rw [bDet_succ_eq_updateRow, Matrix.det_updateRow_eq_dotProduct_adjugate_col]

/-- `Papers.arxiv_2310_14818.bDet` depends only on the local germ of `F` near `x`. -/
theorem bDet_congr_of_eventuallyEq {n : ℕ} [NeZero n] {F G : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (i : ℕ) (h : F =ᶠ[𝓝 x] G) :
    bDet F i =ᶠ[𝓝 x] bDet G i := by
  cases i with
  | zero =>
    filter_upwards [h] with y hy
    simp [bDet_zero, hy]
  | succ m =>
    exact bDetSeq_congr_of_eventuallyEq h

/-- Local `C^k` regularity propagation for `Papers.arxiv_2310_14818.bDet`. -/
theorem contDiffAt_bDet {n : ℕ} [NeZero n] {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {i : ℕ} {k N : WithTop ℕ∞}
    (hk : (i : WithTop ℕ∞) + k ≤ N) (hF : ContDiffAt ℝ N F x) :
    ContDiffAt ℝ k (bDet F i) x := by
  cases i with
  | zero =>
    have hk' : k ≤ N := by simpa using hk
    exact (contDiffAt_pi.mp (hF.of_le hk')) 0
  | succ m =>
    exact contDiffAt_bDetSeq (m := m) (by simpa using hk) hF

/-- Differentiability of `Papers.arxiv_2310_14818.bDet` at `x` from `C^{i + 1}` regularity
of `F`. -/
theorem differentiableAt_bDet {n : ℕ} [NeZero n] {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {i : ℕ} (hF : ContDiffAt ℝ ((i + 1 : ℕ) : WithTop ℕ∞) F x) :
    DifferentiableAt ℝ (bDet F i) x :=
  (contDiffAt_bDet (k := 1) (N := ((i + 1 : ℕ) : WithTop ℕ∞)) (by norm_cast) hF).differentiableAt
    one_ne_zero

end BDeterminants

/-! ### 3. Parameter slices, augmented systems, and `\mathcal{G}`-determinants -/

section GDeterminants

/-- State-variable slice `x ↦ F (x, α)` of a parametrized map
`F : (Fin n → ℝ) × (Fin r → ℝ) → (Fin n → ℝ)`. -/
def paramSlice {n r : ℕ} (F : (Fin n → ℝ) × (Fin r → ℝ) → (Fin n → ℝ))
    (α : Fin r → ℝ) : (Fin n → ℝ) → (Fin n → ℝ) :=
  fun x ↦ F (x, α)

/-- Definitional equation for `Papers.arxiv_2310_14818.paramSlice`. -/
theorem paramSlice_def {n r : ℕ} (F : (Fin n → ℝ) × (Fin r → ℝ) → (Fin n → ℝ))
    (α : Fin r → ℝ) (x : Fin n → ℝ) :
    paramSlice F α x = F (x, α) := by rfl

/-- Evaluation formula for `Papers.arxiv_2310_14818.paramSlice`. -/
@[simp, grind =]
theorem paramSlice_apply {n r : ℕ} (F : (Fin n → ℝ) × (Fin r → ℝ) → (Fin n → ℝ))
    (α : Fin r → ℝ) (x : Fin n → ℝ) :
    paramSlice F α x = F (x, α) := by rfl

/-- Continuous linear equivalence identifying `Fin n ⊕ Fin r → ℝ` with
`(Fin n → ℝ) × (Fin r → ℝ)`. -/
noncomputable def sumProdCLE (n r : ℕ) :
    (Fin n ⊕ Fin r → ℝ) ≃L[ℝ] (Fin n → ℝ) × (Fin r → ℝ) :=
  { toFun := fun p ↦ (p ∘ Sum.inl, p ∘ Sum.inr)
    invFun := fun q ↦ Sum.elim q.1 q.2
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    left_inv := fun p ↦ by ext (i | j) <;> rfl
    right_inv := fun q ↦ by ext <;> rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by
      refine continuous_pi fun x ↦ ?_
      cases x with
      | inl i => exact (continuous_apply i).comp continuous_fst
      | inr j => exact (continuous_apply j).comp continuous_snd }

/-- Forward evaluation of `Papers.arxiv_2310_14818.sumProdCLE`. -/
@[simp, grind =]
theorem sumProdCLE_apply (n r : ℕ) (p : Fin n ⊕ Fin r → ℝ) :
    sumProdCLE n r p = (p ∘ Sum.inl, p ∘ Sum.inr) := by rfl

/-- Inverse evaluation of `Papers.arxiv_2310_14818.sumProdCLE`. -/
@[simp, grind =]
theorem sumProdCLE_symm_apply (n r : ℕ) (x : Fin n → ℝ) (α : Fin r → ℝ) :
    (sumProdCLE n r).symm (x, α) = Sum.elim x α := by rfl

/-- Joint `(x, α)` regularity of `bDetSeq (paramSlice F α) K x` for a parametrized `C^N` map. -/
theorem contDiffAt_bDetSeq_param {n r : ℕ} :
    ∀ {m : ℕ} {F : (Fin n → ℝ) × (Fin r → ℝ) → (Fin n → ℝ)}
      {K : Fin m → Fin n} {x₀ : Fin n → ℝ} {α₀ : Fin r → ℝ} {k N : WithTop ℕ∞},
      ((m + 1 : ℕ) : WithTop ℕ∞) + k ≤ N → ContDiffAt ℝ N F (x₀, α₀) →
      ContDiffAt ℝ k (fun p : (Fin n → ℝ) × (Fin r → ℝ) ↦ bDetSeq (paramSlice F p.2) K p.1)
        (x₀, α₀)
  | 0, F, K, x₀, α₀, k, N, hk, hF => by
    have hk1 : k + 1 ≤ N := by
      have : ((0 + 1 : ℕ) : WithTop ℕ∞) + k = k + 1 := by
        rw [zero_add, Nat.cast_one, add_comm]
      exact this ▸ hk
    have hdet : (fun p : (Fin n → ℝ) × (Fin r → ℝ) ↦ bDetSeq (paramSlice F p.2) K p.1) =
        fun p ↦ (jacobianMap (paramSlice F p.2) p.1).det :=
      funext fun p ↦ bDetSeq_zero (paramSlice F p.2) K p.1
    rw [hdet]
    refine contDiffAt_matrix_det fun i j ↦ ?_
    have hFi : ContDiffAt ℝ N (fun q : ((Fin n → ℝ) × (Fin r → ℝ)) × (Fin n → ℝ) ↦
        F (q.2, q.1.2) i) ((x₀, α₀), x₀) := by
      have hcomp : ContDiffAt ℝ N (fun q : ((Fin n → ℝ) × (Fin r → ℝ)) × (Fin n → ℝ) ↦
          (q.2, q.1.2)) ((x₀, α₀), x₀) :=
        contDiffAt_snd.prodMk (contDiffAt_snd.comp ((x₀, α₀), x₀) contDiffAt_fst)
      exact ((contDiffAt_pi.mp hF) i).comp ((x₀, α₀), x₀) hcomp
    have hfd : ContDiffAt ℝ k (fun p : (Fin n → ℝ) × (Fin r → ℝ) ↦
        fderiv ℝ (fun y ↦ F (y, p.2) i) p.1) (x₀, α₀) :=
      ContDiffAt.fderiv hFi contDiffAt_fst hk1
    simpa [jacobianMap_apply, paramSlice_apply] using hfd.clm_apply contDiffAt_const
  | m + 1, F, K, x₀, α₀, k, N, hk, hF => by
    have hle_init : ((m + 1 : ℕ) : WithTop ℕ∞) + (k + 1) ≤ N := by
      have : ((m + 1 : ℕ) : WithTop ℕ∞) + (k + 1) = ((m + 1 + 1 : ℕ) : WithTop ℕ∞) + k := by
        push_cast
        ac_rfl
      exact this ▸ hk
    have hinit : ContDiffAt ℝ (k + 1)
        (fun p : (Fin n → ℝ) × (Fin r → ℝ) ↦ bDetSeq (paramSlice F p.2) (Fin.init K) p.1)
        (x₀, α₀) :=
      contDiffAt_bDetSeq_param hle_init hF
    have hFk1 : ContDiffAt ℝ (k + 1) F (x₀, α₀) := by
      refine hF.of_le (le_trans ?_ hk)
      have h1le : ((1 : ℕ) : WithTop ℕ∞) ≤ ((m + 2 : ℕ) : WithTop ℕ∞) :=
        Nat.cast_le.mpr (Nat.le_add_left 1 (m + 1))
      rw [add_comm k 1, ← Nat.cast_one]
      exact add_le_add h1le le_rfl
    let G : (Fin n → ℝ) × (Fin r → ℝ) → (Fin n → ℝ) := fun p ↦
      Function.update (F p) (K (Fin.last m)) (bDetSeq (paramSlice F p.2) (Fin.init K) p.1)
    have hG : ContDiffAt ℝ (k + 1) G (x₀, α₀) := by
      rw [contDiffAt_pi]
      intro i
      by_cases hi : i = K (Fin.last m)
      · subst hi
        simpa [G, Function.update_self] using hinit
      · simpa [G, Function.update_of_ne hi] using (contDiffAt_pi.mp hFk1) i
    have hdet : (fun p : (Fin n → ℝ) × (Fin r → ℝ) ↦ bDetSeq (paramSlice F p.2) K p.1) =
        fun p ↦ (jacobianMap (paramSlice G p.2) p.1).det := by
      funext p
      rw [bDetSeq_succ]
      rfl
    rw [hdet]
    refine contDiffAt_matrix_det fun i j ↦ ?_
    have hGi : ContDiffAt ℝ (k + 1) (fun q : ((Fin n → ℝ) × (Fin r → ℝ)) × (Fin n → ℝ) ↦
        G (q.2, q.1.2) i) ((x₀, α₀), x₀) := by
      have hcomp : ContDiffAt ℝ (k + 1) (fun q : ((Fin n → ℝ) × (Fin r → ℝ)) × (Fin n → ℝ) ↦
          (q.2, q.1.2)) ((x₀, α₀), x₀) :=
        contDiffAt_snd.prodMk (contDiffAt_snd.comp ((x₀, α₀), x₀) contDiffAt_fst)
      exact ((contDiffAt_pi.mp hG) i).comp ((x₀, α₀), x₀) hcomp
    have hfd : ContDiffAt ℝ k (fun p : (Fin n → ℝ) × (Fin r → ℝ) ↦
        fderiv ℝ (fun y ↦ G (y, p.2) i) p.1) (x₀, α₀) :=
      ContDiffAt.fderiv hGi contDiffAt_fst le_rfl
    simpa [jacobianMap_apply, paramSlice_apply] using hfd.clm_apply contDiffAt_const

/-- Joint `(x, α)` regularity of `bDet (paramSlice F α) i x` for a parametrized `C^N` map. -/
theorem contDiffAt_bDet_param {n r : ℕ} [NeZero n]
    {F : (Fin n → ℝ) × (Fin r → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ} {α₀ : Fin r → ℝ}
    {i : ℕ} {k N : WithTop ℕ∞} (hk : (i : WithTop ℕ∞) + k ≤ N)
    (hF : ContDiffAt ℝ N F (x₀, α₀)) :
    ContDiffAt ℝ k (fun p : (Fin n → ℝ) × (Fin r → ℝ) ↦ bDet (paramSlice F p.2) i p.1)
      (x₀, α₀) := by
  cases i with
  | zero =>
    have hk' : k ≤ N := by simpa using hk
    simpa [bDet_zero] using (contDiffAt_pi.mp (hF.of_le hk')) 0
  | succ m =>
    have hk' : ((m + 1 : ℕ) : WithTop ℕ∞) + k ≤ N := by simpa using hk
    simpa only [bDet_succ_eq_bDetSeq_zero] using contDiffAt_bDetSeq_param hk' hF

/-- The augmented `(n + m + 1)`-dimensional map
`(f_1, \dots, f_n, \mathcal{B}_1, \mathcal{B}_{2,k_1}, \dots, \mathcal{B}_{m+1,k_1 \dots k_m})`
on `Fin n ⊕ Fin (m + 1) → ℝ`. -/
noncomputable def augSystem {n m : ℕ} (F : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin n → ℝ))
    (K : Fin m → Fin n) (p : Fin n ⊕ Fin (m + 1) → ℝ) : Fin n ⊕ Fin (m + 1) → ℝ :=
  Sum.elim (fun i ↦ F (p ∘ Sum.inl, p ∘ Sum.inr) i)
    (fun j ↦ bDetSeq (paramSlice F (p ∘ Sum.inr))
      (fun t : Fin j.val ↦ K ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_of_lt_succ j.isLt)⟩)
      (p ∘ Sum.inl))

/-- Definitional equation for `Papers.arxiv_2310_14818.augSystem`. -/
theorem augSystem_def {n m : ℕ} (F : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin n → ℝ))
    (K : Fin m → Fin n) (p : Fin n ⊕ Fin (m + 1) → ℝ) :
    augSystem F K p = Sum.elim (fun i ↦ F (p ∘ Sum.inl, p ∘ Sum.inr) i)
      (fun j ↦ bDetSeq (paramSlice F (p ∘ Sum.inr))
        (fun t : Fin j.val ↦ K ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_of_lt_succ j.isLt)⟩)
        (p ∘ Sum.inl)) := by rfl

/-- Evaluation of `Papers.arxiv_2310_14818.augSystem` on state components `Sum.inl i`. -/
@[simp, grind =]
theorem augSystem_apply_inl {n m : ℕ} (F : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin n → ℝ))
    (K : Fin m → Fin n) (p : Fin n ⊕ Fin (m + 1) → ℝ) (i : Fin n) :
    augSystem F K p (Sum.inl i) = F (p ∘ Sum.inl, p ∘ Sum.inr) i := by rfl

/-- Evaluation of `Papers.arxiv_2310_14818.augSystem` on `\mathcal{B}`-determinant components
`Sum.inr j`. -/
@[simp, grind =]
theorem augSystem_apply_inr {n m : ℕ} (F : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin n → ℝ))
    (K : Fin m → Fin n) (p : Fin n ⊕ Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    augSystem F K p (Sum.inr j) = bDetSeq (paramSlice F (p ∘ Sum.inr))
      (fun t : Fin j.val ↦ K ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_of_lt_succ j.isLt)⟩)
      (p ∘ Sum.inl) := by rfl

/-- Regularity propagation to `Papers.arxiv_2310_14818.augSystem` at `Sum.elim x₀ α₀`. -/
theorem contDiffAt_augSystem {n m : ℕ} {F : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin n → ℝ)}
    {K : Fin m → Fin n} {x₀ : Fin n → ℝ} {α₀ : Fin (m + 1) → ℝ} {k N : WithTop ℕ∞}
    (hk : ((m + 1 : ℕ) : WithTop ℕ∞) + k ≤ N) (hF : ContDiffAt ℝ N F (x₀, α₀)) :
    ContDiffAt ℝ k (augSystem F K) (Sum.elim x₀ α₀) := by
  have hcle : sumProdCLE n (m + 1) (Sum.elim x₀ α₀) = (x₀, α₀) := by
    ext <;> rfl
  have hcomp_F : ContDiffAt ℝ N (fun p ↦ F (sumProdCLE n (m + 1) p)) (Sum.elim x₀ α₀) :=
    (hcle ▸ hF).comp (Sum.elim x₀ α₀) (sumProdCLE n (m + 1)).contDiff.contDiffAt
  rw [contDiffAt_pi]
  rintro (i | j)
  · have hFi : ContDiffAt ℝ k (fun p ↦ F (sumProdCLE n (m + 1) p) i) (Sum.elim x₀ α₀) :=
      ((contDiffAt_pi.mp hcomp_F) i).of_le (le_trans le_add_self hk)
    simpa only [augSystem_apply_inl, sumProdCLE_apply] using hFi
  · have hle_j : ((j.val + 1 : ℕ) : WithTop ℕ∞) + k ≤ N := by
      have hle_m : ((j.val + 1 : ℕ) : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) :=
        Nat.cast_le.mpr (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))
      exact le_trans (add_le_add hle_m le_rfl) hk
    let K_j : Fin j.val → Fin n :=
      fun t ↦ K ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_of_lt_succ j.isLt)⟩
    have hj := contDiffAt_bDetSeq_param (K := K_j) hle_j hF
    have hcomp := (hcle ▸ hj).comp (Sum.elim x₀ α₀) (sumProdCLE n (m + 1)).contDiff.contDiffAt
    simpa only [Function.comp_def, augSystem_apply_inr, sumProdCLE_apply] using hcomp

/-- Differentiability of `Papers.arxiv_2310_14818.augSystem` at `Sum.elim x₀ α₀` under
`C^{m + 2}` regularity of `F`. -/
theorem differentiableAt_augSystem {n m : ℕ}
    {F : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin n → ℝ)}
    {K : Fin m → Fin n} {x₀ : Fin n → ℝ} {α₀ : Fin (m + 1) → ℝ}
    (hF : ContDiffAt ℝ ((m + 2 : ℕ) : WithTop ℕ∞) F (x₀, α₀)) :
    DifferentiableAt ℝ (augSystem F K) (Sum.elim x₀ α₀) := by
  have hk : ((m + 1 : ℕ) : WithTop ℕ∞) + 1 ≤ ((m + 2 : ℕ) : WithTop ℕ∞) := by norm_cast
  exact (contDiffAt_augSystem hk hF).differentiableAt one_ne_zero

/-- The extended Jacobian determinant `\mathcal{G}_{m+1, K(m)}` of `F` with respect to
`(x_1, \dots, x_n, \alpha_1, \dots, \alpha_{m+1})`. -/
noncomputable def gDetSeq {n m : ℕ} (F : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin n → ℝ))
    (K : Fin m → Fin n) (x : Fin n → ℝ) (α : Fin (m + 1) → ℝ) : ℝ :=
  (jacobianMap (augSystem F K) (Sum.elim x α)).det

/-- Definitional equation for `Papers.arxiv_2310_14818.gDetSeq`. -/
theorem gDetSeq_def {n m : ℕ} (F : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin n → ℝ))
    (K : Fin m → Fin n) (x : Fin n → ℝ) (α : Fin (m + 1) → ℝ) :
    gDetSeq F K x α = (jacobianMap (augSystem F K) (Sum.elim x α)).det := by rfl

/-- Evaluation formula for `Papers.arxiv_2310_14818.gDetSeq`. -/
@[simp, grind =]
theorem gDetSeq_apply {n m : ℕ} (F : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin n → ℝ))
    (K : Fin m → Fin n) (x : Fin n → ℝ) (α : Fin (m + 1) → ℝ) :
    gDetSeq F K x α = (jacobianMap (augSystem F K) (Sum.elim x α)).det := by rfl

/-- The canonical extended determinant `\mathcal{G}_{m + 1} = \mathcal{G}_{m + 1, 1 \dots 1}`
for `[NeZero n]`. -/
noncomputable def gDet {n m : ℕ} [NeZero n]
    (F : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (α : Fin (m + 1) → ℝ) : ℝ :=
  gDetSeq F (fun _ : Fin m ↦ 0) x α

/-- Definitional equation for `Papers.arxiv_2310_14818.gDet`. -/
theorem gDet_def {n m : ℕ} [NeZero n]
    (F : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (α : Fin (m + 1) → ℝ) :
    gDet F x α = gDetSeq F (fun _ : Fin m ↦ 0) x α := by rfl

/-- Evaluation formula for `Papers.arxiv_2310_14818.gDet`. -/
@[simp, grind =]
theorem gDet_apply {n m : ℕ} [NeZero n]
    (F : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (α : Fin (m + 1) → ℝ) :
    gDet F x α = (jacobianMap (augSystem F (fun _ : Fin m ↦ 0)) (Sum.elim x α)).det := by rfl

/-- Nonvanishing of `\mathcal{G}_{m+1, K}` implies Fréchet invertibility of `augSystem F K` at
`Sum.elim x₀ α₀`. -/
theorem isInvertible_fderiv_augSystem_of_gDetSeq_ne_zero {n m : ℕ}
    {F : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin n → ℝ)} {K : Fin m → Fin n}
    {x₀ : Fin n → ℝ} {α₀ : Fin (m + 1) → ℝ}
    (hF : ContDiffAt ℝ ((m + 2 : ℕ) : WithTop ℕ∞) F (x₀, α₀))
    (hG : gDetSeq F K x₀ α₀ ≠ 0) :
    (fderiv ℝ (augSystem F K) (Sum.elim x₀ α₀)).IsInvertible :=
  (isInvertible_fderiv_iff_det_jacobianMap_ne_zero (differentiableAt_augSystem hF)).mpr hG

end GDeterminants

/-! ### 4. Subrank and underlying catastrophes -/

section SubrankAndCatastrophes

/-- The subrank `\mathrm{subrank}\,F(x)` defined as the minimum rank obtained by zeroing
out (equivalently deleting) any single row of `\nabla F(x)`, bridged directly to
`Matrix.minRowDeletionRank`. -/
noncomputable def subrank {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : ℕ :=
  (jacobianMap F x).minRowDeletionRank

/-- Definitional equation for `Papers.arxiv_2310_14818.subrank`. -/
theorem subrank_def {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    subrank F x = (jacobianMap F x).minRowDeletionRank := by rfl

/-- `Papers.arxiv_2310_14818.subrank` depends only on the local germ of `F` near `x`. -/
theorem subrank_congr_of_eventuallyEq {n : ℕ} {F G : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (h : F =ᶠ[𝓝 x] G) : subrank F x = subrank G x := by
  rw [subrank_def, subrank_def, jacobianMap_congr_of_eventuallyEq h]

/-- `Papers.arxiv_2310_14818.subrank F x` never exceeds `n - 1`. -/
theorem subrank_le_sub_one {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    subrank F x ≤ n - 1 := by
  simpa only [subrank_def, Fintype.card_fin] using
    (jacobianMap F x).minRowDeletionRank_le_card_sub_one

/-- For `[NeZero n]`, `subrank F x = n - 1` holds iff every single-row deletion of `\nabla F(x)`
has corank `1`. -/
theorem subrank_eq_sub_one_iff_forall_rank {n : ℕ} [NeZero n]
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    subrank F x = n - 1 ↔
      ∀ j : Fin n, ((jacobianMap F x).updateRow j 0).rank + 1 = n := by
  simpa only [subrank_def, Fintype.card_fin] using
    Matrix.minRowDeletionRank_eq_card_sub_one_iff_forall_rank (jacobianMap F x)

/-- For `[NeZero n]`, `subrank F x = n - 1` holds iff every set of `n - 1` gradient rows
of `\nabla F(x)` is linearly independent. -/
theorem subrank_eq_sub_one_iff_forall_linearIndependent {n : ℕ} [NeZero n]
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    subrank F x = n - 1 ↔
      ∀ j : Fin n, LinearIndependent ℝ (fun i : {i : Fin n // i ≠ j} ↦ jacobianMap F x i) := by
  simpa only [subrank_def, Fintype.card_fin] using
    Matrix.minRowDeletionRank_eq_card_sub_one_iff_forall_linearIndependent (jacobianMap F x)

/-- For `[NeZero n]`, `subrank F x = n - 1` holds iff every column of `(jacobianMap F x).adjugate`
is nonzero. -/
theorem subrank_eq_sub_one_iff_forall_adjugate_col_ne_zero {n : ℕ} [NeZero n]
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    subrank F x = n - 1 ↔
      ∀ j : Fin n, (fun i ↦ (jacobianMap F x).adjugate i j) ≠ 0 := by
  simpa only [subrank_def, Fintype.card_fin] using
    Matrix.minRowDeletionRank_eq_card_sub_one_iff_forall_adjugate_col_ne_zero (jacobianMap F x)

/-- Full subrank condition `\mathrm{subrank}\,F(x) = n - 1` at `x`. -/
def HasFullSubrankAt {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : Prop :=
  subrank F x = n - 1

/-- Definitional equation for `Papers.arxiv_2310_14818.HasFullSubrankAt`. -/
theorem hasFullSubrankAt_def {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    HasFullSubrankAt F x ↔ subrank F x = n - 1 := by rfl

/-- Unfolding equivalence for `Papers.arxiv_2310_14818.HasFullSubrankAt`. -/
@[simp, grind =]
theorem hasFullSubrankAt_iff {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    HasFullSubrankAt F x ↔ subrank F x = n - 1 := by rfl

/-- `Papers.arxiv_2310_14818.HasFullSubrankAt` depends only on the local germ of `F` near `x`. -/
theorem hasFullSubrankAt_congr_of_eventuallyEq {n : ℕ} {F G : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (h : F =ᶠ[𝓝 x] G) :
    HasFullSubrankAt F x ↔ HasFullSubrankAt G x := by
  simp only [hasFullSubrankAt_iff, subrank_congr_of_eventuallyEq h]

/-- A parametrized vector field `F : (Fin n → ℝ) × (Fin r → ℝ) → (Fin n → ℝ)` exhibits an
**underlying catastrophe** of codimension `r` at `(x₀, α₀)` when `F (x₀, α₀) = 0` and
`\mathcal{B}_i(x₀; α₀) = 0` for all `1 ≤ i ≤ r`. -/
def IsUnderlyingCatastropheAt {n r : ℕ} [NeZero n]
    (F : (Fin n → ℝ) × (Fin r → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) (α₀ : Fin r → ℝ) : Prop :=
  F (x₀, α₀) = 0 ∧ ∀ i : ℕ, 1 ≤ i → i ≤ r → bDet (paramSlice F α₀) i x₀ = 0

/-- Definitional equation for `Papers.arxiv_2310_14818.IsUnderlyingCatastropheAt`. -/
theorem isUnderlyingCatastropheAt_def {n r : ℕ} [NeZero n]
    (F : (Fin n → ℝ) × (Fin r → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) (α₀ : Fin r → ℝ) :
    IsUnderlyingCatastropheAt F x₀ α₀ ↔
      F (x₀, α₀) = 0 ∧ ∀ i : ℕ, 1 ≤ i → i ≤ r → bDet (paramSlice F α₀) i x₀ = 0 :=
  by rfl

/-- Unfolding equivalence for `Papers.arxiv_2310_14818.IsUnderlyingCatastropheAt`. -/
@[simp, grind =]
theorem isUnderlyingCatastropheAt_iff {n r : ℕ} [NeZero n]
    (F : (Fin n → ℝ) × (Fin r → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) (α₀ : Fin r → ℝ) :
    IsUnderlyingCatastropheAt F x₀ α₀ ↔
      F (x₀, α₀) = 0 ∧ ∀ i : ℕ, 1 ≤ i → i ≤ r → bDet (paramSlice F α₀) i x₀ = 0 :=
  by rfl

/-- An underlying catastrophe of codimension `m + 1 ≥ 1` at `(x₀, α₀)` is **full** when
`\mathcal{G}_{m+1, K}(x₀; α₀) ≠ 0` for every index tuple `K : Fin m → Fin n`. -/
def IsFullUnderlyingCatastropheAt {n m : ℕ} [NeZero n]
    (F : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (α₀ : Fin (m + 1) → ℝ) : Prop :=
  IsUnderlyingCatastropheAt F x₀ α₀ ∧ ∀ K : Fin m → Fin n, gDetSeq F K x₀ α₀ ≠ 0

/-- Definitional equation for `Papers.arxiv_2310_14818.IsFullUnderlyingCatastropheAt`. -/
theorem isFullUnderlyingCatastropheAt_def {n m : ℕ} [NeZero n]
    (F : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (α₀ : Fin (m + 1) → ℝ) :
    IsFullUnderlyingCatastropheAt F x₀ α₀ ↔
      IsUnderlyingCatastropheAt F x₀ α₀ ∧ ∀ K : Fin m → Fin n, gDetSeq F K x₀ α₀ ≠ 0 :=
  by rfl

/-- Unfolding equivalence for `Papers.arxiv_2310_14818.IsFullUnderlyingCatastropheAt`. -/
@[simp, grind =]
theorem isFullUnderlyingCatastropheAt_iff {n m : ℕ} [NeZero n]
    (F : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (α₀ : Fin (m + 1) → ℝ) :
    IsFullUnderlyingCatastropheAt F x₀ α₀ ↔
      IsUnderlyingCatastropheAt F x₀ α₀ ∧ ∀ K : Fin m → Fin n, gDetSeq F K x₀ α₀ ≠ 0 :=
  by rfl

end SubrankAndCatastrophes

end Papers.arxiv_2310_14818
