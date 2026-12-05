module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Toan Nguyen, "A short proof of
   Lagrange-Good formula using Dirac delta function", arXiv:2311.05654v1,
   https://arxiv.org/abs/2311.05654v1. Original paper copyright (c) 2023 Minh-Toan Nguyen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05654.FormalPowerSeries
public import Papers.arxiv_2311_05654.LagrangeMap
public import Papers.arxiv_2311_05654.TaylorBridge

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Implicit Analytic Solution and Formal Taylor Identification

This module constructs the global parametric inverse `(x, w) ↦ (lagrangeMap F x)⁻¹(w)`, the
local real-analytic implicit solution `g(x)` to `u = diag(x) f(u)`, and the Jacobian ratio
`φ(g(x)) / det(δ_{ij} - x_i ∂_j f_i(g(x)))` from Section 3 of Minh-Toan Nguyen's *A short proof
of Lagrange-Good formula using Dirac delta function* (`arXiv:2311.05654v1`), and identifies their
formal Taylor series at `0` with `lagrangeGoodSol` and `lagrangeGoodLHS`.

## Main declarations

- `Papers.arxiv_2311_05654.lagrangeInv`: global parametric inverse `(x, w) ↦ (F_x)⁻¹(w)`.
- `Papers.arxiv_2311_05654.contDiffOn_lagrangeInv`: joint `C^∞` regularity of `lagrangeInv`.
- `Papers.arxiv_2311_05654.lagrangeAnalyticSol`: the implicit solution `g(x) = (F_x)⁻¹(0)`.
- `Papers.arxiv_2311_05654.analyticAt_lagrangeAnalyticSol_zero`: real-analyticity of `g` at `0`.
- `Papers.arxiv_2311_05654.lagrangeRatio`: the ratio `φ(g(x)) / det(δ_{ij} - x_i ∂_j f_i(g(x)))`.
- `Papers.arxiv_2311_05654.taylorMvPowerSeries_lagrangeAnalyticSol` and
  `Papers.arxiv_2311_05654.taylorMvPowerSeries_lagrangeRatio`: identification of the formal
  Taylor series of `g` and `lagrangeRatio` with `lagrangeGoodSol` and `lagrangeGoodLHS`.

## Source correspondence

- `lagrange-good.tex` (`arXiv:2311.05654v1`):
  - Section 3: implicit solution `g(x)` and Taylor series identification.
-/

public section

namespace Papers.arxiv_2311_05654

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Matrix.Norms.Operator NNReal Topology

/-! ### Global parametric inverse and joint smoothness -/

section ParametricInverse

/-- Global parametric inverse `(x, w) ↦ (lagrangeMap F x)⁻¹(w)` whenever `lagrangeMap F x` is a
global `C^∞` diffeomorphism, and `0` otherwise. -/
noncomputable def lagrangeInv {n : ℕ} (F : Fin n → ClassCFun n)
    (x w : CoordinateSpace n) : CoordinateSpace n := by
  classical
  exact if hx : IsContDiffDiffeomorph ℝ ∞ (lagrangeMap F x) then
    hx.toContDiffDiffeomorph.symm w
  else 0

/-- Definitional formula for `lagrangeInv`. -/
theorem lagrangeInv_def {n : ℕ} (F : Fin n → ClassCFun n)
    (x w : CoordinateSpace n) :
    lagrangeInv F x w =
      let _ := Classical.propDecidable (IsContDiffDiffeomorph ℝ ∞ (lagrangeMap F x))
      if hx : IsContDiffDiffeomorph ℝ ∞ (lagrangeMap F x) then
        hx.toContDiffDiffeomorph.symm w
      else 0 := by
  rw [lagrangeInv]

/-- Right-inverse property `lagrangeMap F x (lagrangeInv F x w) = w`. -/
theorem lagrangeMap_lagrangeInv {n : ℕ} (F : Fin n → ClassCFun n) {x : CoordinateSpace n}
    (hx : IsContDiffDiffeomorph ℝ ∞ (lagrangeMap F x)) (w : CoordinateSpace n) :
    lagrangeMap F x (lagrangeInv F x w) = w := by
  classical
  have heq : lagrangeInv F x w = hx.toContDiffDiffeomorph.symm w := by
    rw [lagrangeInv_def]
    split_ifs
    rfl
  rw [heq]
  exact hx.apply_toContDiffDiffeomorph_symm w

/-- Left-inverse property `lagrangeInv F x (lagrangeMap F x u) = u`. -/
theorem lagrangeInv_lagrangeMap {n : ℕ} (F : Fin n → ClassCFun n) {x : CoordinateSpace n}
    (hx : IsContDiffDiffeomorph ℝ ∞ (lagrangeMap F x)) (u : CoordinateSpace n) :
    lagrangeInv F x (lagrangeMap F x u) = u := by
  classical
  have heq : lagrangeInv F x (lagrangeMap F x u) =
      hx.toContDiffDiffeomorph.symm (lagrangeMap F x u) := by
    rw [lagrangeInv_def]
    split_ifs
    rfl
  rw [heq]
  exact hx.toContDiffDiffeomorph_symm_apply u

/-- Uniqueness of `lagrangeInv F x w`. -/
theorem eq_lagrangeInv {n : ℕ} (F : Fin n → ClassCFun n) {x u w : CoordinateSpace n}
    (hx : IsContDiffDiffeomorph ℝ ∞ (lagrangeMap F x)) (hu : lagrangeMap F x u = w) :
    u = lagrangeInv F x w := by
  rw [← hu, lagrangeInv_lagrangeMap F hx u]

private theorem hasFDerivAt_augmented {n : ℕ} (F : Fin n → ClassCFun n)
    (x₀ u₀ : CoordinateSpace n) :
    HasFDerivAt
      (fun p : CoordinateSpace n × CoordinateSpace n ↦ (p.1, lagrangeMap F p.1 p.2))
      (ContinuousLinearMap.prod
        (ContinuousLinearMap.fst ℝ (CoordinateSpace n) (CoordinateSpace n))
        ((ContinuousLinearMap.snd ℝ (CoordinateSpace n) (CoordinateSpace n)) -
          (((diagMulBilin n x₀).comp (fderiv ℝ (fVec F) u₀)).comp
              (ContinuousLinearMap.snd ℝ (CoordinateSpace n) (CoordinateSpace n)) +
            ((diagMulBilin n).flip (fVec F u₀)).comp
              (ContinuousLinearMap.fst ℝ (CoordinateSpace n) (CoordinateSpace n)))))
      (x₀, u₀) := by
  have h1 : HasFDerivAt
      (fun p : CoordinateSpace n × CoordinateSpace n ↦ diagMulBilin n p.1)
      ((diagMulBilin n).comp (ContinuousLinearMap.fst ℝ (CoordinateSpace n) (CoordinateSpace n)))
      (x₀, u₀) :=
    (diagMulBilin n).hasFDerivAt.comp (x₀, u₀) (hasFDerivAt_fst (𝕜 := ℝ))
  have h2 : HasFDerivAt
      (fun p : CoordinateSpace n × CoordinateSpace n ↦ fVec F p.2)
      ((fderiv ℝ (fVec F) u₀).comp
        (ContinuousLinearMap.snd ℝ (CoordinateSpace n) (CoordinateSpace n)))
      (x₀, u₀) :=
    (((contDiff_fVec F).differentiable (by simp) u₀).hasFDerivAt).comp (g := fVec F) (x₀, u₀)
      (hasFDerivAt_snd (𝕜 := ℝ))
  have hprod := h1.clm_apply h2
  have hprod_eq : (fun p : CoordinateSpace n × CoordinateSpace n ↦
      diagMulBilin n p.1 (fVec F p.2)) =
      fun p ↦ diagMul p.1 (fVec F p.2) := by
    ext p i; simp [diagMulBilin_apply]
  rw [hprod_eq] at hprod
  have hlhs := (hasFDerivAt_snd (𝕜 := ℝ)).sub hprod
  have hflip : ((diagMulBilin n).comp
      (ContinuousLinearMap.fst ℝ (CoordinateSpace n) (CoordinateSpace n))).flip (fVec F u₀) =
      ((diagMulBilin n).flip (fVec F u₀)).comp
        (ContinuousLinearMap.fst ℝ (CoordinateSpace n) (CoordinateSpace n)) := by
    refine ContinuousLinearMap.ext fun ⟨dx, du⟩ ↦ ?_
    simp
  rw [hflip] at hlhs
  have heq : (fun p : CoordinateSpace n × CoordinateSpace n ↦ (p.1, lagrangeMap F p.1 p.2)) =
      fun p ↦ (p.1, p.2 - diagMul p.1 (fVec F p.2)) := by
    ext p i <;> simp [lagrangeMap_def]
  rw [heq]
  exact (hasFDerivAt_fst (𝕜 := ℝ)).prodMk hlhs

private noncomputable def augmentedEquiv {n : ℕ}
    (A : CoordinateSpace n ≃L[ℝ] CoordinateSpace n)
    (C : CoordinateSpace n →L[ℝ] CoordinateSpace n) :
    (CoordinateSpace n × CoordinateSpace n) ≃L[ℝ] (CoordinateSpace n × CoordinateSpace n) :=
  { toLinearEquiv :=
      { toFun := fun p ↦ (p.1, C p.1 + A p.2)
        invFun := fun q ↦ (q.1, A.symm (q.2 - C q.1))
        map_add' := fun p₁ p₂ ↦ by ext <;> simp [map_add]; abel
        map_smul' := fun r p ↦ by ext <;> simp [map_smul]
        left_inv := fun p ↦ by
          ext
          · rfl
          · simp
        right_inv := fun q ↦ by
          ext
          · rfl
          · simp }
    continuous_toFun := continuous_fst.prodMk ((C.continuous.comp continuous_fst).add
      (A.continuous.comp continuous_snd))
    continuous_invFun := continuous_fst.prodMk (A.symm.continuous.comp
      (continuous_snd.sub (C.continuous.comp continuous_fst))) }

private theorem fderiv_augmented_eq {n : ℕ} (F : Fin n → ClassCFun n)
    {x₀ u₀ : CoordinateSpace n} (hx₀ : IsContDiffDiffeomorph ℝ ∞ (lagrangeMap F x₀)) :
    ∃ e : (CoordinateSpace n × CoordinateSpace n) ≃L[ℝ] (CoordinateSpace n × CoordinateSpace n),
      HasStrictFDerivAt
        (fun p : CoordinateSpace n × CoordinateSpace n ↦ (p.1, lagrangeMap F p.1 p.2))
        (e : (CoordinateSpace n × CoordinateSpace n) →L[ℝ]
          (CoordinateSpace n × CoordinateSpace n))
        (x₀, u₀) := by
  obtain ⟨L_A, hL_A⟩ := hx₀.isInvertible_fderiv (by simp) u₀
  have hA : fderiv ℝ (lagrangeMap F x₀) u₀ =
      ContinuousLinearMap.id ℝ (CoordinateSpace n) -
        (diagMulBilin n x₀).comp (fderiv ℝ (fVec F) u₀) :=
    fderiv_lagrangeMap F x₀ u₀
  let e := augmentedEquiv L_A (-(diagMulBilin n).flip (fVec F u₀))
  have hder : (e : (CoordinateSpace n × CoordinateSpace n) →L[ℝ]
      (CoordinateSpace n × CoordinateSpace n)) =
      ContinuousLinearMap.prod
        (ContinuousLinearMap.fst ℝ (CoordinateSpace n) (CoordinateSpace n))
        ((ContinuousLinearMap.snd ℝ (CoordinateSpace n) (CoordinateSpace n)) -
          (((diagMulBilin n x₀).comp (fderiv ℝ (fVec F) u₀)).comp
              (ContinuousLinearMap.snd ℝ (CoordinateSpace n) (CoordinateSpace n)) +
            ((diagMulBilin n).flip (fVec F u₀)).comp
              (ContinuousLinearMap.fst ℝ (CoordinateSpace n) (CoordinateSpace n)))) := by
    refine ContinuousLinearMap.ext fun ⟨dx, du⟩ ↦ Prod.ext rfl ?_
    have hLA : (L_A : CoordinateSpace n →L[ℝ] CoordinateSpace n) du =
        du - diagMulBilin n x₀ (fderiv ℝ (fVec F) u₀ du) := by
      have := congrFun (congrArg DFunLike.coe (hL_A.trans hA)) du
      simpa using this
    change -(diagMulBilin n).flip (fVec F u₀) dx +
        (L_A : CoordinateSpace n →L[ℝ] CoordinateSpace n) du =
      du - (diagMulBilin n x₀ (fderiv ℝ (fVec F) u₀ du) +
        (diagMulBilin n).flip (fVec F u₀) dx)
    rw [hLA]
    abel
  have hfd : HasFDerivAt
      (fun p : CoordinateSpace n × CoordinateSpace n ↦ (p.1, lagrangeMap F p.1 p.2))
      (e : (CoordinateSpace n × CoordinateSpace n) →L[ℝ]
        (CoordinateSpace n × CoordinateSpace n))
      (x₀, u₀) :=
    hder ▸ hasFDerivAt_augmented F x₀ u₀
  have hs := (contDiff_fst.prodMk (contDiff_lagrangeMap F)).hasStrictFDerivAt
    (x := (x₀, u₀)) (by simp)
  exact ⟨e, hfd.fderiv ▸ hs⟩

/-- On any open set `U` where `lagrangeMap F x` is a global `C^∞` diffeomorphism, the parametric
inverse `(x, w) ↦ lagrangeInv F x w` is jointly `C^∞` on `U ×ˢ Set.univ`. -/
theorem contDiffOn_lagrangeInv_of_isOpen {n : ℕ} (F : Fin n → ClassCFun n)
    {U : Set (CoordinateSpace n)} (hU : IsOpen U)
    (hU_diffeo : ∀ x ∈ U, IsContDiffDiffeomorph ℝ ∞ (lagrangeMap F x)) :
    ContDiffOn ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦ lagrangeInv F p.1 p.2)
      (U ×ˢ Set.univ) := by
  intro ⟨x₀, w₀⟩ hx₀w₀
  have hx₀ : x₀ ∈ U := hx₀w₀.1
  have hdx₀ : IsContDiffDiffeomorph ℝ ∞ (lagrangeMap F x₀) := hU_diffeo x₀ hx₀
  set u₀ : CoordinateSpace n := lagrangeInv F x₀ w₀
  let Ψ : CoordinateSpace n × CoordinateSpace n → CoordinateSpace n × CoordinateSpace n :=
    fun p ↦ (p.1, lagrangeMap F p.1 p.2)
  have hΨ_smooth : ContDiff ℝ ∞ Ψ := contDiff_fst.prodMk (contDiff_lagrangeMap F)
  obtain ⟨e, he⟩ := fderiv_augmented_eq F (u₀ := u₀) hdx₀
  let φ := he.toOpenPartialHomeomorph Ψ
  have hφ_coe : (φ : CoordinateSpace n × CoordinateSpace n →
      CoordinateSpace n × CoordinateSpace n) = Ψ := he.toOpenPartialHomeomorph_coe
  have htarget : (x₀, w₀) ∈ φ.target := by
    have hΨ_eq : φ (x₀, u₀) = (x₀, w₀) := by
      rw [hφ_coe]
      simp [Ψ, u₀, lagrangeMap_lagrangeInv F hdx₀ w₀]
    rw [← hΨ_eq]
    exact φ.map_source he.mem_toOpenPartialHomeomorph_source
  have hφ_symm_cont : ContDiffAt ℝ ∞ φ.symm (x₀, w₀) :=
    (he.contDiffAt_toOpenPartialHomeomorph_symm htarget hΨ_smooth.contDiffAt).of_le le_rfl
  have h_ev : (fun p : CoordinateSpace n × CoordinateSpace n ↦ lagrangeInv F p.1 p.2) =ᶠ[𝓝 (x₀, w₀)]
      fun p ↦ (φ.symm p).2 := by
    have hnhds : (U ×ˢ Set.univ) ∩ φ.target ∈ 𝓝 (x₀, w₀) :=
      Filter.inter_mem ((hU.prod isOpen_univ).mem_nhds hx₀w₀)
        (φ.open_target.mem_nhds htarget)
    filter_upwards [hnhds] with p hp
    have hright : (φ.symm p).1 = p.1 ∧ lagrangeMap F (φ.symm p).1 (φ.symm p).2 = p.2 := by
      have h := φ.right_inv hp.2
      rw [hφ_coe] at h
      exact Prod.ext_iff.mp h
    have hp2 : lagrangeMap F p.1 (φ.symm p).2 = p.2 := hright.1 ▸ hright.2
    exact (eq_lagrangeInv F (hU_diffeo p.1 hp.1.1) hp2).symm
  exact ((contDiffAt_snd.comp (x₀, w₀) hφ_symm_cont).congr_of_eventuallyEq
    h_ev).contDiffWithinAt

/-- On any open ball where `lagrangeMap F x` is a global `C^∞` diffeomorphism, the parametric
inverse `(x, w) ↦ lagrangeInv F x w` is jointly `C^∞`. -/
theorem contDiffOn_lagrangeInv {n : ℕ} (F : Fin n → ClassCFun n) {ε : ℝ}
    (hε : ∀ x ∈ ball (0 : CoordinateSpace n) ε, IsContDiffDiffeomorph ℝ ∞ (lagrangeMap F x)) :
    ContDiffOn ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦ lagrangeInv F p.1 p.2)
      (ball (0 : CoordinateSpace n) ε ×ˢ Set.univ) :=
  contDiffOn_lagrangeInv_of_isOpen F isOpen_ball hε

end ParametricInverse

/-! ### Implicit analytic solution, Jacobian ratio, and Taylor series identification -/

section AnalyticSolution

/-- The implicit analytic solution `g(x)` to `u = diag(x) f(u)`, defined as
`lagrangeInv F x 0`. -/
noncomputable def lagrangeAnalyticSol {n : ℕ} (F : Fin n → ClassCFun n)
    (x : CoordinateSpace n) : CoordinateSpace n :=
  lagrangeInv F x 0

/-- Definitional formula for `lagrangeAnalyticSol`. -/
theorem lagrangeAnalyticSol_def {n : ℕ} (F : Fin n → ClassCFun n) (x : CoordinateSpace n) :
    lagrangeAnalyticSol F x = lagrangeInv F x 0 :=
  (rfl)

/-- `lagrangeAnalyticSol F x` satisfies `lagrangeMap F x (g x) = 0`. -/
theorem lagrangeMap_lagrangeAnalyticSol {n : ℕ} (F : Fin n → ClassCFun n)
    {x : CoordinateSpace n} (hx : IsContDiffDiffeomorph ℝ ∞ (lagrangeMap F x)) :
    lagrangeMap F x (lagrangeAnalyticSol F x) = 0 :=
  lagrangeMap_lagrangeInv F hx 0

/-- Any solution `u` to `lagrangeMap F x u = 0` equals `lagrangeAnalyticSol F x`. -/
theorem eq_lagrangeAnalyticSol {n : ℕ} (F : Fin n → ClassCFun n)
    {x u : CoordinateSpace n} (hx : IsContDiffDiffeomorph ℝ ∞ (lagrangeMap F x))
    (hu : lagrangeMap F x u = 0) :
    u = lagrangeAnalyticSol F x :=
  eq_lagrangeInv F hx hu

/-- Whenever `lagrangeMap F x` is a global `C^∞` diffeomorphism, `lagrangeMap F x u = 0` has
unique solution `lagrangeAnalyticSol F x`. -/
theorem existsUnique_lagrangeMap_eq_zero {n : ℕ} (F : Fin n → ClassCFun n)
    {x : CoordinateSpace n} (hx : IsContDiffDiffeomorph ℝ ∞ (lagrangeMap F x)) :
    ∃! u : CoordinateSpace n, lagrangeMap F x u = 0 :=
  ⟨lagrangeAnalyticSol F x, lagrangeMap_lagrangeAnalyticSol F hx,
    fun _ hu ↦ eq_lagrangeAnalyticSol F hx hu⟩

/-- At `x = 0`, `lagrangeAnalyticSol F 0 = 0`. -/
@[simp]
theorem lagrangeAnalyticSol_zero {n : ℕ} (F : Fin n → ClassCFun n) :
    lagrangeAnalyticSol F 0 = 0 := by
  have h0 : IsContDiffDiffeomorph ℝ ∞ (lagrangeMap F 0) := by
    have hfun : lagrangeMap F 0 = id := by ext u i; simp
    rw [hfun]
    exact isContDiffDiffeomorph_id
  exact (eq_lagrangeAnalyticSol F h0 (by simp)).symm

/-- Coordinate form `g(x)_i = x_i * F_i(g(x))` of the implicit equation. -/
theorem lagrangeAnalyticSol_apply_eq {n : ℕ} (F : Fin n → ClassCFun n)
    {x : CoordinateSpace n} (hx : IsContDiffDiffeomorph ℝ ∞ (lagrangeMap F x)) (i : Fin n) :
    lagrangeAnalyticSol F x i = x i * F i (lagrangeAnalyticSol F x) := by
  have h := congrArg (fun v : CoordinateSpace n ↦ v i) (lagrangeMap_lagrangeAnalyticSol F hx)
  rw [lagrangeMap_apply, PiLp.zero_apply] at h
  exact sub_eq_zero.mp h

/-- `lagrangeAnalyticSol F` is real-analytic at `0` (hence smooth at `0`). -/
theorem analyticAt_lagrangeAnalyticSol_zero {n : ℕ} (F : Fin n → ClassCFun n) :
    AnalyticAt ℝ (lagrangeAnalyticSol F) 0 := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_fVec F
  set ε : ℝ := 1 / ((L : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  have hε : ∀ x ∈ ball (0 : CoordinateSpace n) ε, IsContDiffDiffeomorph ℝ ∞ (lagrangeMap F x) :=
    fun x hx ↦ isContDiffDiffeomorph_lagrangeMap F hL (by
      have h1 : ‖x‖ < 1 / ((L : ℝ) + 1) := mem_ball_zero_iff.mp hx
      calc ‖x‖ * (L : ℝ) ≤ (1 / ((L : ℝ) + 1)) * (L : ℝ) :=
            mul_le_mul_of_nonneg_right h1.le L.2
        _ = (L : ℝ) / ((L : ℝ) + 1) := by ring
        _ < 1 := (div_lt_one (by positivity)).mpr (lt_add_one (L : ℝ)))
  let Ψ : CoordinateSpace n × CoordinateSpace n → CoordinateSpace n × CoordinateSpace n :=
    fun p ↦ (p.1, lagrangeMap F p.1 p.2)
  have hΨ_ana : AnalyticAt ℝ Ψ (0, 0) :=
    analyticAt_fst.prod (analyticAt_lagrangeMap_zero F)
  have h0_diffeo : IsContDiffDiffeomorph ℝ ∞ (lagrangeMap F 0) :=
    hε 0 (Metric.mem_ball_self hε_pos)
  obtain ⟨e, he⟩ := fderiv_augmented_eq F (u₀ := (0 : CoordinateSpace n)) h0_diffeo
  let φ := he.toOpenPartialHomeomorph Ψ
  have hφ_coe : (φ : CoordinateSpace n × CoordinateSpace n →
      CoordinateSpace n × CoordinateSpace n) = Ψ := he.toOpenPartialHomeomorph_coe
  have hφ0 : φ ((0 : CoordinateSpace n), (0 : CoordinateSpace n)) = (0, 0) := by
    rw [hφ_coe]
    simp [Ψ]
  have h_mem : ((0 : CoordinateSpace n), (0 : CoordinateSpace n)) ∈ φ.source :=
    he.mem_toOpenPartialHomeomorph_source
  have h_ana_symm : AnalyticAt ℝ φ.symm ((0 : CoordinateSpace n), (0 : CoordinateSpace n)) := by
    simpa [hφ0] using φ.analyticAt_symm' h_mem hΨ_ana he.hasFDerivAt.fderiv
  have h_ev : lagrangeAnalyticSol F =ᶠ[𝓝 0] fun x ↦ (φ.symm (x, 0)).2 := by
    have htarget : ((0 : CoordinateSpace n), (0 : CoordinateSpace n)) ∈ φ.target := by
      simpa [hφ0] using φ.map_source h_mem
    have hpre : (fun x : CoordinateSpace n ↦ (x, (0 : CoordinateSpace n))) ⁻¹' φ.target ∈
        𝓝 (0 : CoordinateSpace n) :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (φ.open_target.mem_nhds htarget)
    filter_upwards [inter_mem (ball_mem_nhds 0 hε_pos) hpre] with x hx
    have hright : (φ.symm (x, 0)).1 = x ∧
        lagrangeMap F (φ.symm (x, 0)).1 (φ.symm (x, 0)).2 = 0 := by
      have h := φ.right_inv hx.2
      rw [hφ_coe] at h
      exact Prod.ext_iff.mp h
    have hx2 : lagrangeMap F x (φ.symm (x, 0)).2 = 0 :=
      calc lagrangeMap F x (φ.symm (x, 0)).2
          = lagrangeMap F (φ.symm (x, 0)).1 (φ.symm (x, 0)).2 := by rw [hright.1]
        _ = 0 := hright.2
    exact (eq_lagrangeAnalyticSol F (hε x hx.1) hx2).symm
  have hpair : AnalyticAt ℝ
      (fun x : CoordinateSpace n ↦ (x, (0 : CoordinateSpace n))) 0 :=
    analyticAt_id.prod analyticAt_const
  have hcomp_symm : AnalyticAt ℝ (fun x : CoordinateSpace n ↦ φ.symm (x, 0)) 0 :=
    AnalyticAt.comp (g := φ.symm)
      (f := fun x : CoordinateSpace n ↦ (x, (0 : CoordinateSpace n))) h_ana_symm hpair
  have hcomp : AnalyticAt ℝ (fun x : CoordinateSpace n ↦ (φ.symm (x, 0)).2) 0 :=
    AnalyticAt.comp (g := Prod.snd) (f := fun x : CoordinateSpace n ↦ φ.symm (x, 0))
      analyticAt_snd hcomp_symm
  exact hcomp.congr h_ev.symm

/-- `lagrangeAnalyticSol F` is smooth (`ContDiffAt ℝ ∞`) at `0`. -/
theorem contDiffAt_lagrangeAnalyticSol_zero {n : ℕ} (F : Fin n → ClassCFun n) :
    ContDiffAt ℝ ∞ (lagrangeAnalyticSol F) 0 :=
  (analyticAt_lagrangeAnalyticSol_zero F).contDiffAt

/-- The Jacobian-normalized pullback ratio `φ(g(x)) / det(δ_{ij} - x_i ∂_j f_i(g(x)))`. -/
noncomputable def lagrangeRatio {n : ℕ} (F : Fin n → ClassCFun n) (φ : ClassCFun n)
    (x : CoordinateSpace n) : ℝ :=
  φ (lagrangeAnalyticSol F x) /
    LinearMap.det (fderiv ℝ (lagrangeMap F x) (lagrangeAnalyticSol F x) :
      CoordinateSpace n →ₗ[ℝ] CoordinateSpace n)

/-- Definitional formula for `lagrangeRatio`. -/
theorem lagrangeRatio_def {n : ℕ} (F : Fin n → ClassCFun n) (φ : ClassCFun n)
    (x : CoordinateSpace n) :
    lagrangeRatio F φ x =
      φ (lagrangeAnalyticSol F x) /
        LinearMap.det (fderiv ℝ (lagrangeMap F x) (lagrangeAnalyticSol F x) :
          CoordinateSpace n →ₗ[ℝ] CoordinateSpace n) :=
  (rfl)

/-- Matrix entries of `fderiv ℝ (lagrangeMap F x) u` in the standard orthonormal basis. -/
theorem toMatrix_fderiv_lagrangeMap {n : ℕ} (F : Fin n → ClassCFun n)
    (x u : CoordinateSpace n) (i j : Fin n) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (fderiv ℝ (lagrangeMap F x) u : CoordinateSpace n →ₗ[ℝ] CoordinateSpace n) i j =
      (if i = j then 1 else 0) - x i * coordinateDeriv [j] (F i) u := by
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  change (fderiv ℝ (lagrangeMap F x) u (EuclideanSpace.single j 1)) i = _
  rw [fderiv_lagrangeMap, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, diagMulBilin_apply, PiLp.sub_apply, diagMul_apply]
  have hf_coord : (fderiv ℝ (fVec F) u (EuclideanSpace.single j 1)) i =
      coordinateDeriv [j] (F i) u := by
    have hproj : (F i : CoordinateSpace n → ℝ) =
        (EuclideanSpace.proj i : CoordinateSpace n →L[ℝ] ℝ) ∘ fVec F := by
      ext v; simp
    have hfderiv : fderiv ℝ (F i : CoordinateSpace n → ℝ) u =
        (EuclideanSpace.proj i : CoordinateSpace n →L[ℝ] ℝ).comp (fderiv ℝ (fVec F) u) := by
      rw [hproj]
      exact ((EuclideanSpace.proj i : CoordinateSpace n →L[ℝ] ℝ).hasFDerivAt.comp u
        ((contDiff_fVec F).differentiable (by simp) u).hasFDerivAt).fderiv
    rw [coordinateDeriv_cons, coordinateDeriv_nil, hfderiv]
    rfl
  rw [hf_coord]
  congr 1
  simp [PiLp.single_apply]

/-- Determinant identity `det(DF_x(u)) = det(δ_{ij} - x_i ∂_j f_i(u))`. -/
theorem det_fderiv_lagrangeMap_eq {n : ℕ} (F : Fin n → ClassCFun n)
    (x u : CoordinateSpace n) :
    LinearMap.det (fderiv ℝ (lagrangeMap F x) u :
        CoordinateSpace n →ₗ[ℝ] CoordinateSpace n) =
      Matrix.det (Matrix.of fun i j ↦
        (if i = j then 1 else 0) - x i * coordinateDeriv [j] (F i) u) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  congr 1
  ext i j
  exact toMatrix_fderiv_lagrangeMap F x u i j

private theorem contDiffAt_det_matrix_of {n : ℕ} (A : Fin n → Fin n → CoordinateSpace n → ℝ)
    (x : CoordinateSpace n) (hA : ∀ i j, ContDiffAt ℝ ∞ (A i j) x) :
    ContDiffAt ℝ ∞ (fun y : CoordinateSpace n ↦ (Matrix.of fun i j ↦ A i j y).det) x := by
  let rowsToMatrix : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
      cont := (continuous_id : Continuous (fun M : Fin n → Fin n → ℝ ↦ M)).matrixOf }
  have hmat : ContDiffAt ℝ ∞ (fun y : CoordinateSpace n ↦ fun i j ↦ A i j y) x :=
    contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ hA i j
  exact (Matrix.contDiff_det.contDiffAt).comp x (rowsToMatrix.contDiff.contDiffAt.comp x hmat)

/-- `lagrangeRatio F φ` is smooth (`ContDiffAt ℝ ∞`) at `0`. -/
theorem contDiffAt_lagrangeRatio_zero {n : ℕ} (F : Fin n → ClassCFun n) (φ : ClassCFun n) :
    ContDiffAt ℝ ∞ (lagrangeRatio F φ) 0 := by
  have hg := contDiffAt_lagrangeAnalyticSol_zero F
  have hnum : ContDiffAt ℝ ∞ (fun x ↦ φ (lagrangeAnalyticSol F x)) 0 :=
    ContDiffAt.comp 0 (by rw [lagrangeAnalyticSol_zero]; exact φ.contDiff.contDiffAt) hg
  have hentry : ∀ i j : Fin n, ContDiffAt ℝ ∞
      (fun x : CoordinateSpace n ↦ (if i = j then (1 : ℝ) else 0) -
        x i * coordinateDeriv [j] (F i) (lagrangeAnalyticSol F x))
      0 := fun i j ↦ by
    have hxi : ContDiffAt ℝ ∞ (fun x : CoordinateSpace n ↦ x i) 0 :=
      (EuclideanSpace.proj i : CoordinateSpace n →L[ℝ] ℝ).contDiff.contDiffAt
    have hd : ContDiffAt ℝ ∞ (coordinateDeriv [j] (F i : CoordinateSpace n → ℝ)) 0 :=
      ((F i).contDiff.coordinateDeriv [j]).contDiffAt
    have hd_comp : ContDiffAt ℝ ∞
        (fun x ↦ coordinateDeriv [j] (F i : CoordinateSpace n → ℝ) (lagrangeAnalyticSol F x)) 0 :=
      ContDiffAt.comp 0 (by rw [lagrangeAnalyticSol_zero]; exact hd) hg
    exact contDiffAt_const.sub (hxi.mul hd_comp)
  have hdet : ContDiffAt ℝ ∞
      (fun x : CoordinateSpace n ↦
        LinearMap.det (fderiv ℝ (lagrangeMap F x) (lagrangeAnalyticSol F x) :
          CoordinateSpace n →ₗ[ℝ] CoordinateSpace n)) 0 := by
    simp_rw [det_fderiv_lagrangeMap_eq]
    exact contDiffAt_det_matrix_of _ 0 hentry
  have hdet0 : LinearMap.det (fderiv ℝ (lagrangeMap F 0) (lagrangeAnalyticSol F 0) :
      CoordinateSpace n →ₗ[ℝ] CoordinateSpace n) ≠ 0 := by
    rw [lagrangeAnalyticSol_zero, det_fderiv_lagrangeMap_eq]
    have h1 : (Matrix.of fun i j : Fin n ↦
        (if i = j then (1 : ℝ) else 0) - (0 : CoordinateSpace n) i *
          coordinateDeriv [j] (F i) 0) = 1 := by
      ext i j
      simp [Matrix.one_apply]
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  have hrat : lagrangeRatio F φ = fun x ↦ φ (lagrangeAnalyticSol F x) /
      LinearMap.det (fderiv ℝ (lagrangeMap F x) (lagrangeAnalyticSol F x) :
        CoordinateSpace n →ₗ[ℝ] CoordinateSpace n) := by
    ext x; rw [lagrangeRatio_def]
  rw [hrat]
  exact hnum.div hdet hdet0

/-- The formal Taylor series of `lagrangeAnalyticSol F` equals `lagrangeGoodSol` of the Taylor
series of `F`. -/
theorem taylorMvPowerSeries_lagrangeAnalyticSol {n : ℕ} (F : Fin n → ClassCFun n) :
    (fun i : Fin n ↦ taylorMvPowerSeries (fun x ↦ lagrangeAnalyticSol F x i)) =
      lagrangeGoodSol (fun i ↦ taylorMvPowerSeries (F i)) := by
  refine eq_lagrangeGoodSol fun i ↦ ?_
  obtain ⟨L, hL⟩ := exists_lipschitzWith_fVec F
  set ε : ℝ := 1 / ((L : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  have h_ev : (fun x : CoordinateSpace n ↦ lagrangeAnalyticSol F x i) =ᶠ[𝓝 0]
      fun x ↦ x i * F i (lagrangeAnalyticSol F x) := by
    filter_upwards [ball_mem_nhds 0 hε_pos] with x hx
    have hdx := isContDiffDiffeomorph_lagrangeMap F hL (by
      have h1 : ‖x‖ < 1 / ((L : ℝ) + 1) := mem_ball_zero_iff.mp hx
      calc ‖x‖ * (L : ℝ) ≤ (1 / ((L : ℝ) + 1)) * (L : ℝ) :=
            mul_le_mul_of_nonneg_right h1.le L.2
        _ = (L : ℝ) / ((L : ℝ) + 1) := by ring
        _ < 1 := (div_lt_one (by positivity)).mpr (lt_add_one (L : ℝ)))
    exact lagrangeAnalyticSol_apply_eq F hdx i
  have hg := contDiffAt_lagrangeAnalyticSol_zero F
  have hgi : ∀ j, ContDiffAt ℝ ∞ (fun x ↦ lagrangeAnalyticSol F x j) 0 := fun j ↦
    ((EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ).contDiff.contDiffAt).comp 0 hg
  have hgi0 : ∀ j, lagrangeAnalyticSol F 0 j = 0 := fun j ↦ by
    rw [lagrangeAnalyticSol_zero, PiLp.zero_apply]
  have hFi_comp : ContDiffAt ℝ ∞ (fun x ↦ F i (lagrangeAnalyticSol F x)) 0 :=
    ContDiffAt.comp 0 (by rw [lagrangeAnalyticSol_zero]; exact (F i).contDiff.contDiffAt) hg
  have hcomp : taylorMvPowerSeries (fun x ↦ F i (lagrangeAnalyticSol F x)) =
      MvPowerSeries.subst (fun j ↦ taylorMvPowerSeries (fun x ↦ lagrangeAnalyticSol F x j))
        (taylorMvPowerSeries (F i)) := by
    have hvec : (fun x ↦ F i (lagrangeAnalyticSol F x)) =
        fun x ↦ F i ((EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦ lagrangeAnalyticSol F x j) := by
      ext x
      congr 1
    rw [hvec]
    exact taylorMvPowerSeries_comp ((F i).contDiff.contDiffAt) hgi hgi0
  have hproj_i : ContDiffAt ℝ ∞ (fun x : CoordinateSpace n ↦ x i) 0 :=
    (EuclideanSpace.proj i : CoordinateSpace n →L[ℝ] ℝ).contDiff.contDiffAt
  rw [taylorMvPowerSeries_congr h_ev, taylorMvPowerSeries_mul hproj_i hFi_comp,
    taylorMvPowerSeries_proj, hcomp]

/-- The formal Taylor series of `lagrangeRatio F φ` equals `lagrangeGoodLHS` of the Taylor series
of `F` and `φ`. -/
theorem taylorMvPowerSeries_lagrangeRatio {n : ℕ} (F : Fin n → ClassCFun n) (φ : ClassCFun n) :
    taylorMvPowerSeries (lagrangeRatio F φ) =
      lagrangeGoodLHS (fun i ↦ taylorMvPowerSeries (F i))
        (lagrangeGoodSol fun i ↦ taylorMvPowerSeries (F i)) (taylorMvPowerSeries φ) := by
  have hg := contDiffAt_lagrangeAnalyticSol_zero F
  have hgi : ∀ j, ContDiffAt ℝ ∞ (fun x ↦ lagrangeAnalyticSol F x j) 0 := fun j ↦
    ((EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ).contDiff.contDiffAt).comp 0 hg
  have hgi0 : ∀ j, lagrangeAnalyticSol F 0 j = 0 := fun j ↦ by
    rw [lagrangeAnalyticSol_zero, PiLp.zero_apply]
  have hsol : (fun j ↦ taylorMvPowerSeries (fun x ↦ lagrangeAnalyticSol F x j)) =
      lagrangeGoodSol fun i ↦ taylorMvPowerSeries (F i) :=
    taylorMvPowerSeries_lagrangeAnalyticSol F
  have hcomp_fun : ∀ (ψ : CoordinateSpace n → ℝ), ContDiffAt ℝ ∞ ψ 0 →
      taylorMvPowerSeries (fun x ↦ ψ (lagrangeAnalyticSol F x)) =
        MvPowerSeries.subst (lagrangeGoodSol fun i ↦ taylorMvPowerSeries (F i))
          (taylorMvPowerSeries ψ) := by
    intro ψ hψ
    have hvec : (fun x ↦ ψ (lagrangeAnalyticSol F x)) =
        fun x ↦ ψ ((EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦ lagrangeAnalyticSol F x j) := by
      ext x; congr 1
    rw [hvec, taylorMvPowerSeries_comp hψ hgi hgi0, hsol]
  have hnum_cont : ContDiffAt ℝ ∞ (fun x ↦ φ (lagrangeAnalyticSol F x)) 0 :=
    ContDiffAt.comp 0 (by rw [lagrangeAnalyticSol_zero]; exact φ.contDiff.contDiffAt) hg
  have hentry : ∀ i j : Fin n, ContDiffAt ℝ ∞
      (fun x : CoordinateSpace n ↦ (if i = j then (1 : ℝ) else 0) -
        x i * coordinateDeriv [j] (F i) (lagrangeAnalyticSol F x))
      0 := fun i j ↦ by
    have hxi : ContDiffAt ℝ ∞ (fun x : CoordinateSpace n ↦ x i) 0 :=
      (EuclideanSpace.proj i : CoordinateSpace n →L[ℝ] ℝ).contDiff.contDiffAt
    have hd : ContDiffAt ℝ ∞ (coordinateDeriv [j] (F i : CoordinateSpace n → ℝ)) 0 :=
      ((F i).contDiff.coordinateDeriv [j]).contDiffAt
    have hd_comp : ContDiffAt ℝ ∞
        (fun x ↦ coordinateDeriv [j] (F i : CoordinateSpace n → ℝ) (lagrangeAnalyticSol F x)) 0 :=
      ContDiffAt.comp 0 (by rw [lagrangeAnalyticSol_zero]; exact hd) hg
    exact contDiffAt_const.sub (hxi.mul hd_comp)
  have hdet_cont : ContDiffAt ℝ ∞
      (fun x : CoordinateSpace n ↦
        LinearMap.det (fderiv ℝ (lagrangeMap F x) (lagrangeAnalyticSol F x) :
          CoordinateSpace n →ₗ[ℝ] CoordinateSpace n)) 0 := by
    simp_rw [det_fderiv_lagrangeMap_eq]
    exact contDiffAt_det_matrix_of _ 0 hentry
  have hdet0 : LinearMap.det (fderiv ℝ (lagrangeMap F 0) (lagrangeAnalyticSol F 0) :
      CoordinateSpace n →ₗ[ℝ] CoordinateSpace n) ≠ 0 := by
    rw [lagrangeAnalyticSol_zero, det_fderiv_lagrangeMap_eq]
    have h1 : (Matrix.of fun i j : Fin n ↦
        (if i = j then (1 : ℝ) else 0) - (0 : CoordinateSpace n) i *
          coordinateDeriv [j] (F i) 0) = 1 := by
      ext i j; simp [Matrix.one_apply]
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  have hdet_taylor :
      taylorMvPowerSeries (fun x ↦
        LinearMap.det (fderiv ℝ (lagrangeMap F x) (lagrangeAnalyticSol F x) :
          CoordinateSpace n →ₗ[ℝ] CoordinateSpace n)) =
        (lagrangeGoodJac (fun i ↦ taylorMvPowerSeries (F i))
          (lagrangeGoodSol fun i ↦ taylorMvPowerSeries (F i))).det := by
    simp_rw [det_fderiv_lagrangeMap_eq]
    rw [taylorMvPowerSeries_det _ hentry]
    have hmat_eq : (Matrix.of fun i j ↦ taylorMvPowerSeries fun x ↦
          (if i = j then (1 : ℝ) else 0) -
            x i * coordinateDeriv [j] (F i) (lagrangeAnalyticSol F x)) =
        lagrangeGoodJac (fun i ↦ taylorMvPowerSeries (F i))
          (lagrangeGoodSol fun i ↦ taylorMvPowerSeries (F i)) := by
      ext i j
      have hd : ContDiffAt ℝ ∞ (coordinateDeriv [j] (F i : CoordinateSpace n → ℝ)) 0 :=
        ((F i).contDiff.coordinateDeriv [j]).contDiffAt
      have hd_comp : ContDiffAt ℝ ∞
          (fun x ↦ coordinateDeriv [j] (F i : CoordinateSpace n → ℝ)
            (lagrangeAnalyticSol F x)) 0 :=
        ContDiffAt.comp 0 (by rw [lagrangeAnalyticSol_zero]; exact hd) hg
      have hcomp_d : taylorMvPowerSeries (fun x ↦
          coordinateDeriv [j] (F i) (lagrangeAnalyticSol F x)) =
          MvPowerSeries.subst (lagrangeGoodSol fun l ↦ taylorMvPowerSeries (F l))
            (MvPowerSeries.pderiv j (taylorMvPowerSeries (F i))) := by
        rw [hcomp_fun _ hd, taylorMvPowerSeries_pderiv j (F i).contDiff.contDiffAt]
      have hdelta : taylorMvPowerSeries (fun _ : CoordinateSpace n ↦ if i = j then (1 : ℝ) else 0) =
          if i = j then 1 else 0 := by
        split_ifs <;> simp
      have hproj_i : ContDiffAt ℝ ∞ (fun x : CoordinateSpace n ↦ x i) 0 :=
        (EuclideanSpace.proj i : CoordinateSpace n →L[ℝ] ℝ).contDiff.contDiffAt
      rw [Matrix.of_apply, lagrangeGoodJac_apply,
        taylorMvPowerSeries_sub contDiffAt_const (hproj_i.mul hd_comp),
        hdelta, taylorMvPowerSeries_mul hproj_i hd_comp, taylorMvPowerSeries_proj, hcomp_d]
    rw [hmat_eq]
  have hrat : lagrangeRatio F φ = fun x ↦ φ (lagrangeAnalyticSol F x) /
      LinearMap.det (fderiv ℝ (lagrangeMap F x) (lagrangeAnalyticSol F x) :
        CoordinateSpace n →ₗ[ℝ] CoordinateSpace n) := by
    ext x; rw [lagrangeRatio_def]
  rw [hrat, taylorMvPowerSeries_div hnum_cont hdet_cont hdet0,
    hcomp_fun φ φ.contDiff.contDiffAt, hdet_taylor, lagrangeGoodLHS_def]

end AnalyticSolution

end Papers.arxiv_2311_05654
