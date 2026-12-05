module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer L. Gordon, Manav Kant, Eric Ma,
   Leonard J. Schulman, Andrei Staicu, "Identifiability of Product of Experts Models",
   arXiv:2310.09397 (v1), https://arxiv.org/abs/2310.09397. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2310_09397.SymmetricMethod

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.FieldTheory.RatFunc.NumDenom
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# General Rational-Function Identifiability Criterion (Appendix A)

Formalizes `not_locallyIdentifiableAt_of_det_jacobian_eq_zero` and Appendix A (`Jac-cond`,
Theorem `blowup`): a symmetric rational product map $y \mapsto (\prod_j \mathbf{p}_i(y_j))_i$
over $\mathbb{C}$ is locally identifiable (at some regular point, and equivalently Lebesgue-a.e.)
iff $M(\mathbf{p}, \eta)$ has rank $\ell$ over $\mathbb{Q}$, plus the real-coefficient corollary
(`blowup_real_ae`, `blowup_real_iff`). Under standard Lean axioms; no source discrepancies.
-/

noncomputable section
public section
namespace Papers.arxiv_2310_09397

open scoped BigOperators Matrix
open Polynomial MeasureTheory

/-! ### Constant-rank non-identifiability via the Inverse Function Theorem -/

/-- If `f : (Fin ℓ → 𝕜) → (Fin ℓ → 𝕜)` ($\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$) is $C^1$ on
an open set `U` with Jacobian `J` satisfying `Matrix.det (J x) = 0` for all `x ∈ U`, then `f` is
not locally identifiable at any `x₀ ∈ U`. -/
theorem not_locallyIdentifiableAt_of_det_jacobian_eq_zero {𝕜 : Type*} [RCLike 𝕜] {ℓ : ℕ}
    {U : Set (Fin ℓ → 𝕜)} (hU : IsOpen U) {f : (Fin ℓ → 𝕜) → (Fin ℓ → 𝕜)}
    {J : (Fin ℓ → 𝕜) → Matrix (Fin ℓ) (Fin ℓ) 𝕜} (hf_cd : ContDiffOn 𝕜 1 f U)
    (hf_fd : ∀ x ∈ U, HasFDerivAt f (Matrix.mulVecLin (J x)).toContinuousLinearMap x)
    (hdet : ∀ x ∈ U, Matrix.det (J x) = 0) {x₀ : Fin ℓ → 𝕜} (hx₀ : x₀ ∈ U) :
    ¬ LocallyIdentifiableAt f x₀ := by
  intro hloc; obtain ⟨V, hV, hinj⟩ := (locallyIdentifiableAt_iff f x₀).mp hloc; classical
  let B := U ∩ interior V; have hB_open : IsOpen B := hU.inter isOpen_interior
  have hx₀B : x₀ ∈ B := ⟨hx₀, mem_interior_iff_mem_nhds.mpr hV⟩
  have hB_inj : Set.InjOn f B := hinj.mono (Set.inter_subset_right.trans interior_subset)
  let Df (x : Fin ℓ → 𝕜) := (fderiv 𝕜 f x).toLinearMap
  let rk (x : Fin ℓ → 𝕜) := Module.finrank 𝕜 (LinearMap.range (Df x))
  let Sr := (Finset.range (ℓ + 1)).filter fun k ↦ ∃ x ∈ B, rk x = k
  have hSr {x} (hx : x ∈ B) : rk x ∈ Sr := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((LinearMap.range (Df x)).finrank_le.trans_eq (by simp))), x, hx, rfl⟩
  obtain ⟨_, x₁, hx₁B, hrx₁⟩ := Finset.mem_filter.mp (Finset.max'_mem Sr ⟨rk x₀, hSr hx₀B⟩)
  let L₀ := fderiv 𝕜 f x₁
  obtain ⟨k₀, hk₀_ne, hk₀_mv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hdet x₁ hx₁B.1)
  have hk₀ : L₀ k₀ = 0 := by
    rw [show L₀ = fderiv 𝕜 f x₁ from rfl, (hf_fd x₁ hx₁B.1).fderiv]; simpa using hk₀_mv
  let W := LinearMap.range (Df x₁); obtain ⟨W', hW⟩ := W.exists_isCompl
  have hWc : IsCompl (LinearMap.range W.subtype) W' := by simpa using hW
  let PW := LinearMap.linearProjOfIsCompl W' W.subtype Subtype.val_injective hWc
  have hPWl := LinearMap.linearProjOfIsCompl_apply_left W' W.subtype Subtype.val_injective hWc
  obtain ⟨R₀, hR₀⟩ :=
    (Df x₁).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  let R : (Fin ℓ → 𝕜) →L[𝕜] (Fin ℓ → 𝕜) := (R₀.comp PW).toContinuousLinearMap
  let PS := R.comp L₀; let Q := ContinuousLinearMap.id 𝕜 (Fin ℓ → 𝕜) - PS
  let PSₗ : (Fin ℓ → 𝕜) →ₗ[𝕜] (Fin ℓ → 𝕜) := PS
  have hL₀R₀ (w : ↥W) : L₀ (R₀ w) = w.1 := congrArg Subtype.val (DFunLike.congr_fun hR₀ w)
  have hPS_R : PS.comp R = R := ContinuousLinearMap.ext fun y ↦ by
    change R₀ (PW (L₀ (R₀ (PW y)))) = R₀ (PW y); rw [hL₀R₀]; exact congrArg R₀ (hPWl (PW y))
  have hPS_Q : PS.comp Q = 0 := ContinuousLinearMap.ext fun v ↦ by
    change R (L₀ (v - R (L₀ v))) = 0; rw [map_sub, map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun hPS_R (L₀ v)).symm
  have hr_PS : rk x₁ ≤ Module.finrank 𝕜 (LinearMap.range PSₗ) := by
    have hLPS : (Df x₁).comp PSₗ = Df x₁ := LinearMap.ext fun v ↦ by
      change L₀ (R₀ (PW (W.subtype ⟨L₀ v, LinearMap.mem_range_self _ v⟩))) = L₀ v
      rw [hPWl, hL₀R₀]
    have hle := Submodule.finrank_map_le (Df x₁) (LinearMap.range PSₗ)
    rwa [← LinearMap.range_comp, hLPS] at hle
  let Φ (x : Fin ℓ → 𝕜) := R (f x) + Q x
  let idE : (Fin ℓ → 𝕜) →L[𝕜] (Fin ℓ → 𝕜) := ContinuousLinearEquiv.refl 𝕜 (Fin ℓ → 𝕜)
  have hf_at := hf_cd.contDiffAt (hU.mem_nhds hx₁B.1)
  have hΦ_cd := (R.contDiff.contDiffAt.comp x₁ hf_at).add Q.contDiff.contDiffAt
  have hΦ_fd : HasFDerivAt Φ idE x₁ := by
    rw [show idE = PS + Q from (add_sub_cancel PS _).symm]
    exact (R.hasFDerivAt.comp x₁ (hf_at.differentiableAt (by simp)).hasFDerivAt).add Q.hasFDerivAt
  let φ := hΦ_cd.toOpenPartialHomeomorph Φ hΦ_fd (by simp)
  have hinv := hΦ_cd.to_localInverse hΦ_fd (by simp)
  obtain ⟨ψ', ⟨u_inv, hu_inv, hψ'_fd⟩, _⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hinv
  let yline (t : 𝕜) := Φ x₁ + t • k₀
  let γ (t : 𝕜) := hΦ_cd.localInverse hΦ_fd (by simp) (yline t)
  have hyline_da (t : 𝕜) : HasDerivAt yline k₀ t := by
    simpa [yline] using ((hasDerivAt_id t).smul_const k₀).const_add (Φ x₁)
  have hγ0 : γ 0 = x₁ := by
    dsimp [γ, yline]; rw [zero_smul, add_zero]
    exact hΦ_cd.localInverse_apply_image hΦ_fd (by simp)
  have hyc : ContinuousAt yline 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hnear : ∀ᶠ t : 𝕜 in nhds 0, yline t ∈ φ.target ∩ u_inv ∧ γ t ∈ B := by
    have h0 : yline 0 = Φ x₁ := by simp [yline]
    exact (hyc.eventually_mem (Filter.inter_mem (h0 ▸ φ.open_target.mem_nhds
      (hΦ_cd.image_mem_toOpenPartialHomeomorph_target hΦ_fd (by simp))) (h0 ▸ hu_inv))).and
      ((hinv.continuousAt.comp_of_eq hyc h0).eventually_mem
        (by change B ∈ nhds (γ 0); rw [hγ0]; exact hB_open.mem_nhds hx₁B))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  have hball' {t : 𝕜} (ht : t ∈ Metric.ball (0 : 𝕜) ε) :=
    hball (by simpa [dist_zero_right] using ht)
  have hderiv0 (t : 𝕜) (ht : t ∈ Metric.ball (0 : 𝕜) ε) : deriv (fun s ↦ f (γ s)) t = 0 := by
    obtain ⟨⟨hyt, hyu⟩, hyB⟩ := hball' ht; have hf_γ := hf_fd (γ t) hyB.1
    have hΦ_γ_fd : HasFDerivAt Φ (R.comp (fderiv 𝕜 f (γ t)) + Q) (γ t) := by
      rw [hf_γ.fderiv]; exact (R.hasFDerivAt.comp (γ t) hf_γ).add Q.hasFDerivAt
    have hcomp_eq : (Φ ∘ hΦ_cd.localInverse hΦ_fd (by simp)) =ᶠ[nhds (yline t)] id :=
      Filter.Eventually.mono (φ.open_target.mem_nhds hyt) fun _ hz ↦ φ.right_inv hz
    have hΦ_ψ : (R.comp (fderiv 𝕜 f (γ t)) + Q).comp (ψ' (yline t)) =
        ContinuousLinearMap.id 𝕜 (Fin ℓ → 𝕜) := (hΦ_γ_fd.comp (yline t) (hψ'_fd _ hyu)).unique
      ((hasFDerivAt_id (yline t)).congr_of_eventuallyEq hcomp_eq)
    have hPS_comp : PS.comp (R.comp (fderiv 𝕜 f (γ t)) + Q) = R.comp (fderiv 𝕜 f (γ t)) := by
      rw [ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc, hPS_R, hPS_Q, add_zero]
    let Rg : (Fin ℓ → 𝕜) →ₗ[𝕜] (Fin ℓ → 𝕜) := R.comp (fderiv 𝕜 f (γ t))
    have hker_eq : LinearMap.ker (Df (γ t)) = LinearMap.ker Rg := by
      have hrng : LinearMap.range Rg = LinearMap.range PSₗ := by
        change LinearMap.range (R.comp (fderiv 𝕜 f (γ t)) : (Fin ℓ → 𝕜) →ₗ[𝕜] (Fin ℓ → 𝕜)) = _
        rw [← hPS_comp]; exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
          fun v ↦ ⟨ψ' (yline t) v, DFunLike.congr_fun hΦ_ψ v⟩)
      have := LinearMap.finrank_range_add_finrank_ker (Df (γ t))
      have := LinearMap.finrank_range_add_finrank_ker Rg
      have hle := (hrx₁.symm ▸ Finset.le_max' Sr _ (hSr hyB)).trans hr_PS
      dsimp [rk] at hle; rw [← hrng] at hle
      exact Submodule.eq_of_le_of_finrank_le (LinearMap.ker_le_ker_comp _ _) (by omega)
    have hgk : fderiv 𝕜 f (γ t) (ψ' (yline t) k₀) = 0 :=
      show ψ' (yline t) k₀ ∈ LinearMap.ker (Df (γ t)) from hker_eq ▸ by
        have h1 := congrArg PS (DFunLike.congr_fun hΦ_ψ k₀)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          show PS k₀ = 0 from by change R (L₀ k₀) = 0; rw [hk₀, map_zero]] at h1
        rwa [← ContinuousLinearMap.comp_apply, hPS_comp] at h1
    change deriv (f ∘ γ) t = 0
    rw [(hf_γ.comp_hasDerivAt t ((hψ'_fd _ hyu).comp_hasDerivAt t (hyline_da t))).deriv]
    change (Matrix.mulVecLin (J (γ t))).toContinuousLinearMap (ψ' (yline t) k₀) = 0
    rwa [← hf_γ.fderiv]
  let t₁ : 𝕜 := ((ε / 2 : ℝ) : 𝕜)
  have ht₁ : t₁ ∈ Metric.ball (0 : 𝕜) ε := by
    rw [Metric.mem_ball, dist_zero_right, RCLike.norm_ofReal, abs_of_pos (half_pos hε)]; linarith
  have hconst_f : f (γ t₁) = f x₁ := by
    simpa [Function.comp_def, hγ0] using Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball (0 : 𝕜) ε).isPreconnected
      (fun s hs ↦ ((hf_fd (γ s) (hball' hs).2.1).comp_hasDerivAt s
        ((hψ'_fd _ (hball' hs).1.2).comp_hasDerivAt s
          (hyline_da s))).differentiableAt.differentiableWithinAt)
      hderiv0 ht₁ (Metric.mem_ball_self hε)
  have hmid := hball' ht₁
  have hΦ_eq := congrArg φ (hB_inj hmid.2 hx₁B hconst_f)
  rw [show γ t₁ = φ.symm (yline t₁) from rfl, φ.right_inv hmid.1.1] at hΦ_eq
  exact hk₀_ne ((smul_eq_zero.mp (add_eq_left.mp hΦ_eq)).resolve_left
    fun h0 ↦ by have : ε / 2 = 0 := RCLike.ofReal_eq_zero.mp h0; linarith)

/-! ### Rational symmetric maps, Jacobian, cleared determinant, and order matrix -/

/-- Regular domain of `ratSymmMap P`, where no denominator vanishes. -/
def ratSymmRegDom {𝕜 : Type*} [Field 𝕜] {ℓ : ℕ} (P : Fin ℓ → RatFunc 𝕜) : Set (Fin ℓ → 𝕜) :=
  {y | ∀ i j, (RatFunc.denom (P i)).eval (y j) ≠ 0}
/-- Membership characterization of `ratSymmRegDom`. -/
@[simp] theorem mem_ratSymmRegDom_iff {𝕜 : Type*} [Field 𝕜] {ℓ : ℕ} (P : Fin ℓ → RatFunc 𝕜)
    (y : Fin ℓ → 𝕜) : y ∈ ratSymmRegDom P ↔ ∀ i j, (RatFunc.denom (P i)).eval (y j) ≠ 0 := by rfl

/-- Symmetric rational map $q_i(y) = \prod_{j=1}^\ell \mathbf{p}_i(y_j)$. -/
def ratSymmMap {𝕜 : Type*} [Field 𝕜] {ℓ : ℕ} (P : Fin ℓ → RatFunc 𝕜) (y : Fin ℓ → 𝕜) :
    Fin ℓ → 𝕜 := fun i ↦ ∏ j, (RatFunc.num (P i)).eval (y j) / (RatFunc.denom (P i)).eval (y j)
/-- Unapplied formula for `ratSymmMap`. -/
theorem ratSymmMap_def {𝕜 : Type*} [Field 𝕜] {ℓ : ℕ} (P : Fin ℓ → RatFunc 𝕜) : ratSymmMap P =
    fun y i ↦ ∏ j, (RatFunc.num (P i)).eval (y j) / (RatFunc.denom (P i)).eval (y j) := by rfl
/-- Coordinate evaluation of `ratSymmMap`. -/
@[simp] theorem ratSymmMap_apply {𝕜 : Type*} [Field 𝕜] {ℓ : ℕ} (P : Fin ℓ → RatFunc 𝕜)
    (y : Fin ℓ → 𝕜) (i : Fin ℓ) : ratSymmMap P y i =
      ∏ j, (RatFunc.num (P i)).eval (y j) / (RatFunc.denom (P i)).eval (y j) := by rfl

/-- Symbolic quotient-rule Jacobian matrix of `ratSymmMap P` at `y`. -/
def ratSymmJacobian {𝕜 : Type*} [Field 𝕜] {ℓ : ℕ} (P : Fin ℓ → RatFunc 𝕜) (y : Fin ℓ → 𝕜) :
    Matrix (Fin ℓ) (Fin ℓ) 𝕜 := Matrix.of fun i j ↦
  (∏ k ∈ Finset.univ.erase j, (P i).num.eval (y k) / (P i).denom.eval (y k)) *
    (((P i).num.derivative.eval (y j) * (P i).denom.eval (y j) -
      (P i).num.eval (y j) * (P i).denom.derivative.eval (y j)) / ((P i).denom.eval (y j)) ^ 2)
/-- Entrywise formula for `ratSymmJacobian`. -/
@[simp] theorem ratSymmJacobian_apply {𝕜 : Type*} [Field 𝕜] {ℓ : ℕ} (P : Fin ℓ → RatFunc 𝕜)
    (y : Fin ℓ → 𝕜) (i j : Fin ℓ) : ratSymmJacobian P y i j =
      (∏ k ∈ Finset.univ.erase j, (P i).num.eval (y k) / (P i).denom.eval (y k)) *
        (((P i).num.derivative.eval (y j) * (P i).denom.eval (y j) -
          (P i).num.eval (y j) * (P i).denom.derivative.eval (y j)) /
          ((P i).denom.eval (y j)) ^ 2) := by rfl

/-- $\mathbb{Q}$-valued root/pole order matrix $M(\mathbf{p}, \eta)_{i, j} = M(\mathbf{p}_i,
\eta_j)$. -/
def orderMatrix {ℓ L : ℕ} (P : Fin ℓ → RatFunc ℂ) (η : Fin L → ℂ) : Matrix (Fin ℓ) (Fin L) ℚ :=
  Matrix.of fun i j ↦ (orderAt (P i) (η j) : ℚ)
/-- Entrywise formula for `orderMatrix`. -/
@[simp] theorem orderMatrix_apply {ℓ L : ℕ} (P : Fin ℓ → RatFunc ℂ) (η : Fin L → ℂ)
    (i : Fin ℓ) (j : Fin L) : orderMatrix P η i j = (orderAt (P i) (η j) : ℚ) := by rfl

private lemma isOpen_forall_poly_ne_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ℓ : ℕ}
    (q : Fin ℓ → 𝕜[X]) : IsOpen {y : Fin ℓ → 𝕜 | ∀ i j : Fin ℓ, (q i).eval (y j) ≠ 0} := by
  simpa [Set.ofPred_forall] using isOpen_iInter_of_finite fun (i : Fin ℓ) ↦
    isOpen_iInter_of_finite fun (j : Fin ℓ) ↦
      isOpen_ne.preimage ((q i).continuous.comp (continuous_apply j))

private lemma ratSymmMap_contDiffOn {𝕜 : Type*} [RCLike 𝕜] {ℓ : ℕ} (P : Fin ℓ → RatFunc 𝕜) :
    ContDiffOn 𝕜 1 (ratSymmMap P) (ratSymmRegDom P) := by
  refine contDiffOn_pi.mpr fun i ↦ contDiffOn_prod fun j _ ↦ ?_
  have hp (p : 𝕜[X]) : ContDiffOn 𝕜 1 (fun y : Fin ℓ → 𝕜 ↦ p.eval (y j)) (ratSymmRegDom P) :=
    ((p.contDiff_aeval 1).comp (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin ℓ ↦ 𝕜)
      j).contDiff).contDiffOn
  exact (hp _).div (hp _) fun y hy ↦ hy i j

private lemma ratSymmMap_hasFDerivAt {𝕜 : Type*} [RCLike 𝕜] {ℓ : ℕ} (P : Fin ℓ → RatFunc 𝕜)
    {y : Fin ℓ → 𝕜} (hy : y ∈ ratSymmRegDom P) : HasFDerivAt (ratSymmMap P)
      (Matrix.mulVecLin (ratSymmJacobian P y)).toContinuousLinearMap y := by
  let π (j : Fin ℓ) := ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin ℓ ↦ 𝕜) j
  refine hasFDerivAt_pi'' fun i ↦ ?_
  rw [show (π i).comp (Matrix.mulVecLin (ratSymmJacobian P y)).toContinuousLinearMap =
      ∑ j : Fin ℓ, (∏ k ∈ Finset.univ.erase j, (P i).num.eval (y k) / (P i).denom.eval (y k)) •
        ((((P i).num.derivative.eval (y j) * (P i).denom.eval (y j) -
          (P i).num.eval (y j) * (P i).denom.derivative.eval (y j)) /
          ((P i).denom.eval (y j)) ^ 2) • π j)
    from by ext v; simp [π, Matrix.mulVec, dotProduct, mul_assoc]]
  exact HasFDerivAt.finsetProd (u := Finset.univ) fun j _ ↦ by
    simpa [Function.comp_def, π] using (((P i).num.hasDerivAt (y j)).div
      ((P i).denom.hasDerivAt (y j)) (hy i j)).comp_hasFDerivAt y (π j).hasFDerivAt

private lemma locallyIdentifiableAt_ratSymmMap_of_det_ne_zero {𝕜 : Type*} [RCLike 𝕜] {ℓ : ℕ}
    (P : Fin ℓ → RatFunc 𝕜) {y : Fin ℓ → 𝕜} (hy : y ∈ ratSymmRegDom P)
    (hdet : Matrix.det (ratSymmJacobian P y) ≠ 0) : LocallyIdentifiableAt (ratSymmMap P) y := by
  set M := ratSymmJacobian P y; have hu := isUnit_iff_ne_zero.mpr hdet
  let eL := (LinearEquiv.ofLinearMap M.mulVecLin M⁻¹.mulVecLin
    (LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hu])
    (LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu])
    ).toContinuousLinearEquiv
  have hf' : HasFDerivAt (ratSymmMap P) (eL : (Fin ℓ → 𝕜) →L[𝕜] (Fin ℓ → 𝕜)) y := by
    convert ratSymmMap_hasFDerivAt P hy; ext v; rfl
  have hcd := (ratSymmMap_contDiffOn P).contDiffAt
    ((isOpen_forall_poly_ne_zero fun i ↦ (P i).denom).mem_nhds hy)
  let φ := hcd.toOpenPartialHomeomorph (ratSymmMap P) hf' (by simp)
  rw [locallyIdentifiableAt_iff]; exact ⟨φ.source, φ.open_source.mem_nhds
    (hcd.mem_toOpenPartialHomeomorph_source hf' (by simp)), fun _ ha _ hb ↦ φ.injOn ha hb⟩

private lemma eval_aeval_mvX {K : Type*} [CommRing K] {ℓ : ℕ} (p : K[X]) (y : Fin ℓ → K)
    (j : Fin ℓ) : MvPolynomial.eval y (aeval (MvPolynomial.X j) p) = p.eval (y j) := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => simp [map_add, hp, hq] | monomial => simp

private def ratSymmClearedJacPoly {K : Type*} [Field K] {ℓ : ℕ} (P : Fin ℓ → RatFunc K) :
    Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (Fin ℓ) K) := Matrix.of fun i j ↦
  (∏ k ∈ Finset.univ.erase j, aeval (MvPolynomial.X k) ((P i).num * (P i).denom)) *
    aeval (MvPolynomial.X j)
      ((P i).num.derivative * (P i).denom - (P i).num * (P i).denom.derivative)

private def ratSymmClearedJacDet {K : Type*} [Field K] {ℓ : ℕ} (P : Fin ℓ → RatFunc K) :
    MvPolynomial (Fin ℓ) K := Matrix.det (ratSymmClearedJacPoly P)

private lemma eval_ratSymmClearedJacDet {𝕜 : Type*} [Field 𝕜] {ℓ : ℕ} (P : Fin ℓ → RatFunc 𝕜)
    {y : Fin ℓ → 𝕜} (hy : y ∈ ratSymmRegDom P) :
    (∏ i : Fin ℓ, ∏ k : Fin ℓ, ((RatFunc.denom (P i)).eval (y k)) ^ 2) *
        Matrix.det (ratSymmJacobian P y) = MvPolynomial.eval y (ratSymmClearedJacDet P) := by
  let D : Matrix (Fin ℓ) (Fin ℓ) 𝕜 :=
    Matrix.diagonal fun i ↦ ∏ k : Fin ℓ, ((P i).denom.eval (y k)) ^ 2
  have hmul : D * ratSymmJacobian P y = (ratSymmClearedJacPoly P).map (MvPolynomial.eval y) := by
    ext i j; simp only [D, Matrix.diagonal_mul, ratSymmJacobian_apply, Matrix.map_apply,
      ratSymmClearedJacPoly, Matrix.of_apply, map_mul, map_prod, eval_aeval_mvX, eval_mul,
      eval_sub]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm (_ ^ 2),
      mul_mul_mul_comm, mul_div_cancel₀ _ (pow_ne_zero 2 (hy i j))]
    congr 1; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by field_simp [hy i k]
  rw [← Matrix.det_diagonal, ← Matrix.det_mul, hmul, ratSymmClearedJacDet, RingHom.map_det]; rfl

private lemma det_eq_zero_of_eval_cleared_eq_zero {𝕜 : Type*} [Field 𝕜] {ℓ : ℕ}
    {P : Fin ℓ → RatFunc 𝕜} {y : Fin ℓ → 𝕜} (hy : y ∈ ratSymmRegDom P)
    (hΔ : MvPolynomial.eval y (ratSymmClearedJacDet P) = 0) :
    Matrix.det (ratSymmJacobian P y) = 0 :=
  (mul_eq_zero.mp ((eval_ratSymmClearedJacDet P hy).trans hΔ)).resolve_left
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun k _ ↦
      pow_ne_zero 2 (hy i k))

private lemma ratSymmClearedJacDet_ne_zero_of_det_ne_zero {𝕜 : Type*} [Field 𝕜] {ℓ : ℕ}
    (P : Fin ℓ → RatFunc 𝕜) {y₀ : Fin ℓ → 𝕜} (hy₀ : y₀ ∈ ratSymmRegDom P)
    (hdet : Matrix.det (ratSymmJacobian P y₀) ≠ 0) : ratSymmClearedJacDet P ≠ 0 :=
  fun h0 ↦ hdet (det_eq_zero_of_eval_cleared_eq_zero hy₀ (by simp [h0]))

private lemma nullSingletonClass_complex_volume : NullSingletonClass (volume : Measure ℂ) :=
  ⟨fun c ↦ by
    have himg : Complex.measurableEquivPi ⁻¹' ({Complex.measurableEquivPi c} : Set (Fin 2 → ℝ)) =
        {c} := by ext x; simp [Complex.ext_iff]
    rw [← himg, Complex.volume_preserving_equiv_pi.measure_preimage
      (measurableSet_singleton _).nullMeasurableSet]; exact measure_singleton _⟩

private lemma aeval_mvX_ne_zero {K : Type*} [Field K] [Infinite K] {ℓ : ℕ} {p : K[X]}
    (hp : p ≠ 0) (j : Fin ℓ) : aeval (MvPolynomial.X j) p ≠ (0 : MvPolynomial (Fin ℓ) K) :=
  fun h0 ↦ by classical
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset p.roots.toFinset
    exact ht (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr
      (by simpa [eval_aeval_mvX] using congrArg (MvPolynomial.eval (fun _ ↦ t)) h0)))

private def ratSymmZeroFreeDom {K : Type*} [Field K] {ℓ : ℕ} (P : Fin ℓ → RatFunc K) :
    Set (Fin ℓ → K) := {y | ∀ i j, (P i).num.eval (y j) ≠ 0 ∧ (P i).denom.eval (y j) ≠ 0}

private lemma ratSymmZeroFreeDom_eq {K : Type*} [Field K] {ℓ : ℕ} (P : Fin ℓ → RatFunc K) :
    ratSymmZeroFreeDom P = {y | ∀ i j, ((P i).num * (P i).denom).eval (y j) ≠ 0} :=
  Set.ext fun _ ↦ by simp [ratSymmZeroFreeDom]

private lemma forall_poly_ne_zero_compl_null {𝕜 : Type*} [Field 𝕜] [Infinite 𝕜] [MeasureSpace 𝕜]
    [MeasurableSingletonClass 𝕜] [MeasurableAdd₂ 𝕜] [MeasurableMul₂ 𝕜]
    [SigmaFinite (volume : Measure 𝕜)] (hns : NullSingletonClass (volume : Measure 𝕜)) {ℓ : ℕ}
    (q : Fin ℓ → 𝕜[X]) (hq : ∀ i, q i ≠ 0) :
    (volume : Measure (Fin ℓ → 𝕜)) {y | ∀ i j : Fin ℓ, (q i).eval (y j) ≠ 0}ᶜ = 0 := by
  let D : MvPolynomial (Fin ℓ) 𝕜 := ∏ i : Fin ℓ, ∏ j : Fin ℓ, aeval (MvPolynomial.X j) (q i)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr
    fun j _ ↦ aeval_mvX_ne_zero (hq i) j
  convert MvPolynomial.volume_setOfPred_eval_eq_zero D hD using 2
  ext y; simp [D, map_prod, eval_aeval_mvX, Finset.prod_eq_zero_iff]

private lemma ae_mem_ratSymmRegDom {𝕜 : Type*} [Field 𝕜] [Infinite 𝕜] [MeasureSpace 𝕜]
    [MeasurableSingletonClass 𝕜] [MeasurableAdd₂ 𝕜] [MeasurableMul₂ 𝕜]
    [SigmaFinite (volume : Measure 𝕜)] (hns : NullSingletonClass (volume : Measure 𝕜)) {ℓ : ℕ}
    (P : Fin ℓ → RatFunc 𝕜) : ∀ᵐ y ∂(volume : Measure (Fin ℓ → 𝕜)), y ∈ ratSymmRegDom P :=
  mem_ae_iff.mpr (forall_poly_ne_zero_compl_null hns _ fun i ↦ RatFunc.denom_ne_zero (P i))

private lemma ae_locallyIdentifiableAt_ratSymmMap {𝕜 : Type*} [RCLike 𝕜] [MeasureSpace 𝕜]
    [MeasurableSingletonClass 𝕜] [MeasurableAdd₂ 𝕜] [MeasurableMul₂ 𝕜]
    [SigmaFinite (volume : Measure 𝕜)] (hns : NullSingletonClass (volume : Measure 𝕜)) {ℓ : ℕ}
    (P : Fin ℓ → RatFunc 𝕜) (hΔ_ne : ratSymmClearedJacDet P ≠ 0) :
    ∀ᵐ y ∂(volume : Measure (Fin ℓ → 𝕜)), LocallyIdentifiableAt (ratSymmMap P) y := by
  filter_upwards [ae_mem_ratSymmRegDom hns P,
    compl_mem_ae_iff.mpr (MvPolynomial.volume_setOfPred_eval_eq_zero _ hΔ_ne)] with y hy_reg hy_Δ
  exact locallyIdentifiableAt_ratSymmMap_of_det_ne_zero P hy_reg
    fun h0 ↦ hy_Δ ((eval_ratSymmClearedJacDet P hy_reg).symm.trans (by rw [h0, mul_zero]))

/-! ### Auxiliary rational-function power evaluation and "Only If" direction -/

private lemma div_zpow_eq_toNat {K : Type*} [Field K] (a b : K) (z : ℤ) :
    (a / b) ^ z = (a ^ z.toNat * b ^ (-z).toNat) / (b ^ z.toNat * a ^ (-z).toNat) := by
  cases z with
  | ofNat n => simp [div_pow, Int.toNat_of_nonpos (by omega : -(n : ℤ) ≤ 0)]
  | negSucc n => simp [zpow_negSucc, div_pow, inv_div, Int.toNat_negSucc]

private lemma ratFunc_prod_zpow_eval {K : Type*} [Field K] {ℓ : ℕ} (P : Fin ℓ → RatFunc K)
    (hP : ∀ i, P i ≠ 0) (e : Fin ℓ → ℤ) {z : K}
    (hz : ∀ i, (RatFunc.num (P i)).eval z ≠ 0 ∧ (RatFunc.denom (P i)).eval z ≠ 0) :
    (RatFunc.denom (∏ i : Fin ℓ, (P i) ^ (e i))).eval z ≠ 0 ∧
      (RatFunc.num (∏ i : Fin ℓ, (P i) ^ (e i))).eval z /
          (RatFunc.denom (∏ i : Fin ℓ, (P i) ^ (e i))).eval z =
        ∏ i : Fin ℓ, ((RatFunc.num (P i)).eval z / (RatFunc.denom (P i)).eval z) ^ (e i) := by
  let numR := ∏ i : Fin ℓ, (P i).num ^ (e i).toNat * (P i).denom ^ (-e i).toNat
  let denR := ∏ i : Fin ℓ, (P i).denom ^ (e i).toNat * (P i).num ^ (-e i).toNat
  have hdenR_ne : denR ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    mul_ne_zero (pow_ne_zero _ (RatFunc.denom_ne_zero (P i)))
      (pow_ne_zero _ (RatFunc.num_ne_zero (hP i)))
  have hdenRz : denR.eval z ≠ 0 := by
    simpa [denR, eval_prod] using Finset.prod_ne_zero_iff.mpr
      fun i _ ↦ mul_ne_zero (pow_ne_zero _ (hz i).2) (pow_ne_zero _ (hz i).1)
  have hr_eq : (∏ i : Fin ℓ, (P i) ^ (e i)) =
      algebraMap K[X] (RatFunc K) numR / algebraMap K[X] (RatFunc K) denR := by
    have hfac (i : Fin ℓ) : (P i) ^ (e i) =
        algebraMap K[X] (RatFunc K) ((P i).num ^ (e i).toNat * (P i).denom ^ (-e i).toNat) /
        algebraMap K[X] (RatFunc K) ((P i).denom ^ (e i).toNat * (P i).num ^ (-e i).toNat) := by
      nth_rw 1 [← RatFunc.num_div_denom (P i), div_zpow_eq_toNat]; simp only [map_mul, map_pow]
    simp_rw [hfac, Finset.prod_div_distrib, ← map_prod]; rfl
  have hrden_ne : (RatFunc.denom (∏ i : Fin ℓ, (P i) ^ (e i))).eval z ≠ 0 := fun h0 ↦ hdenRz
    (eval_eq_zero_of_dvd_of_eval_eq_zero ((RatFunc.denom_dvd hdenR_ne).mpr ⟨numR, hr_eq⟩) h0)
  refine ⟨hrden_ne, ?_⟩
  have hmul_eval := congrArg (eval z) ((RatFunc.num_mul_eq_mul_denom_iff hdenR_ne).mpr hr_eq)
  simp only [eval_mul] at hmul_eval
  rw [(div_eq_div_iff hrden_ne hdenRz).mpr (by rw [hmul_eval, mul_comm])]
  simp only [numR, denR, eval_prod, eval_mul, eval_pow, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (div_zpow_eq_toNat _ _ _).symm

private lemma ratFunc_prod_zpow_const_of_orderAt_zero {ℓ : ℕ} (P : Fin ℓ → RatFunc ℂ)
    (hP : ∀ i, P i ≠ 0) (v : Fin ℓ → ℤ)
    (hzero : ∀ z : ℂ, ∑ i : Fin ℓ, v i * orderAt (P i) z = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ,
      (∀ i, (RatFunc.num (P i)).eval z ≠ 0 ∧ (RatFunc.denom (P i)).eval z ≠ 0) →
      (∏ i : Fin ℓ, ((RatFunc.num (P i)).eval z / (RatFunc.denom (P i)).eval z) ^ (v i)) = c := by
  let R : RatFunc ℂ := ∏ i : Fin ℓ, (P i) ^ (v i)
  have hR_ne : R ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ (hP i)
  have hR_ord (z : ℂ) : orderAt R z = 0 := by
    rw [orderAt_prod _ _ (fun i _ ↦ zpow_ne_zero _ (hP i))]; simp_rw [orderAt_zpow]; exact hzero z
  have hconst (p : ℂ[X]) (hp : p ≠ 0) (hr : ∀ z, p.eval z ≠ 0) : ∃ c : ℂ, p = Polynomial.C c :=
    ⟨_, IsAlgClosed.roots_eq_zero_iff.mp
      (Multiset.eq_zero_iff_forall_notMem.mpr fun z hz ↦ hr z ((mem_roots hp).mp hz))⟩
  have h0 (z : ℂ) := (orderAt_eq_zero_iff hR_ne z).mp (hR_ord z)
  obtain ⟨a, ha⟩ := hconst R.num (RatFunc.num_ne_zero hR_ne) fun z ↦ (h0 z).1
  obtain ⟨b, hb⟩ := hconst R.denom (RatFunc.denom_ne_zero R) fun z ↦ (h0 z).2
  refine ⟨a / b, div_ne_zero (fun h0 ↦ RatFunc.num_ne_zero hR_ne (by simp [ha, h0]))
    (fun h0 ↦ RatFunc.denom_ne_zero R (by simp [hb, h0])), fun z hz ↦ ?_⟩
  rw [← (ratFunc_prod_zpow_eval P hP v hz).2, ha, hb, eval_C, eval_C]

/-- "Only If" direction of Theorem `blowup`: if `(orderMatrix P η).rank < ℓ`, then `ratSymmMap P`
is not locally identifiable at any point of `ratSymmRegDom P`. -/
theorem blowup_only_if {ℓ L : ℕ} (P : Fin ℓ → RatFunc ℂ) (η : Fin L → ℂ)
    (hP : ∀ i, P i ≠ 0) (hcover : ∀ i (z : ℂ), orderAt (P i) z ≠ 0 → z ∈ Set.range η)
    (hrank : (orderMatrix P η).rank < ℓ) :
    ∀ y₀ ∈ ratSymmRegDom P, ¬ LocallyIdentifiableAt (ratSymmMap P) y₀ := by
  have hnot_inj : ¬ Function.Injective (orderMatrix P η).vecMul := by
    rw [← Matrix.rank_eq_card_iff_vecMul_injective, Fintype.card_fin]; exact hrank.ne
  obtain ⟨w₁, w₂, heq_mul, hne_w⟩ := Function.not_injective_iff.mp hnot_inj
  let w := w₁ - w₂
  have hw_mul : (orderMatrix P η).vecMul w = 0 := by
    dsimp [w]; rw [Matrix.sub_vecMul, heq_mul, sub_self]
  let D : ℤ := ∏ i : Fin ℓ, ((w i).den : ℤ)
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ Int.natCast_ne_zero.mpr (w i).den_nz
  let v : Fin ℓ → ℤ := fun i ↦ (w i).num * ∏ k ∈ Finset.univ.erase i, ((w k).den : ℤ)
  have hv_cast (i : Fin ℓ) : (v i : ℚ) = (D : ℚ) * w i := by
    have hs :=
      (Finset.mul_prod_erase Finset.univ (fun k ↦ ((w k).den : ℤ)) (Finset.mem_univ i)).symm
    simp only [v, show D = _ from hs, Int.cast_mul, Int.cast_natCast]
    rw [← Rat.mul_den_eq_num]; ring
  have hv_ne : v ≠ 0 := fun h0 ↦ sub_ne_zero.mpr hne_w (funext fun i ↦ by
    have hvi : v i = 0 := congrFun h0 i
    exact (mul_eq_zero.mp (by rw [← hv_cast i, hvi, Int.cast_zero])).resolve_left
      (Int.cast_ne_zero.mpr hD_ne))
  have hzero (z : ℂ) : ∑ i : Fin ℓ, v i * orderAt (P i) z = 0 := by
    by_cases hex : ∃ i, orderAt (P i) z ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hex; obtain ⟨j, rfl⟩ := hcover i₀ z hi₀
      apply Int.cast_injective (α := ℚ); simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero]
      have hj : ∑ i : Fin ℓ, w i * (orderAt (P i) (η j) : ℚ) = 0 := by
        simpa [Matrix.vecMul, dotProduct] using congrFun hw_mul j
      simp_rw [hv_cast, mul_assoc, ← Finset.mul_sum, hj, mul_zero]
    · push Not at hex; simp [hex]
  obtain ⟨c, _, hc_eq⟩ := ratFunc_prod_zpow_const_of_orderAt_zero P hP v hzero
  have hW_sub : ratSymmZeroFreeDom P ⊆ ratSymmRegDom P := fun _ hy i j ↦ (hy i j).2
  let H (y : Fin ℓ → ℂ) : ℂ := ∏ i : Fin ℓ, (ratSymmMap P y i) ^ (v i)
  have hH_const : ∀ y ∈ ratSymmZeroFreeDom P, H y = c ^ ℓ := fun y hy ↦ by
    dsimp [H]; simp_rw [ratSymmMap_apply, ← Finset.prod_zpow]; rw [Finset.prod_comm]
    simp [Finset.prod_congr rfl fun j _ ↦ hc_eq (y j) (fun i ↦ hy i j)]
  have hW_open : IsOpen (ratSymmZeroFreeDom P) := by
    rw [ratSymmZeroFreeDom_eq]; exact isOpen_forall_poly_ne_zero _
  have hdet_W : ∀ y ∈ ratSymmZeroFreeDom P, Matrix.det (ratSymmJacobian P y) = 0 := fun y hy ↦ by
    have hq_ne (i : Fin ℓ) : ratSymmMap P y i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ div_ne_zero (hy i j).1 (hy i j).2
    have hH_fd0 : HasFDerivAt H (0 : (Fin ℓ → ℂ) →L[ℂ] ℂ) y :=
      (hasFDerivAt_const (c ^ ℓ) y).congr_of_eventuallyEq
        (Filter.Eventually.mono (hW_open.mem_nhds hy) hH_const)
    let π (i : Fin ℓ) := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ℓ ↦ ℂ) i
    have hpow_fd (i : Fin ℓ) : HasFDerivAt (fun x ↦ (ratSymmMap P x i) ^ (v i))
        (((v i : ℂ) * (ratSymmMap P y i) ^ (v i - 1)) •
          ((π i).comp (Matrix.mulVecLin (ratSymmJacobian P y)).toContinuousLinearMap)) y := by
      simpa only [Function.comp_def, π, ContinuousLinearMap.proj_apply] using
        (hasDerivAt_zpow (v i) (ratSymmMap P y i) (Or.inl (hq_ne i))).comp_hasFDerivAt
          y ((π i).hasFDerivAt.comp y (ratSymmMap_hasFDerivAt P (hW_sub hy)))
    have hlin := hH_fd0.unique (HasFDerivAt.finsetProd (u := Finset.univ) fun i _ ↦ hpow_fd i)
    let u (i : Fin ℓ) : ℂ := (∏ k ∈ Finset.univ.erase i, (ratSymmMap P y k) ^ (v k)) *
      ((v i : ℂ) * (ratSymmMap P y i) ^ (v i - 1))
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    have hu_ne : u ≠ 0 := fun h0 ↦ (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ zpow_ne_zero _ (hq_ne k))
      (mul_ne_zero (Int.cast_ne_zero.mpr hi₀) (zpow_ne_zero _ (hq_ne i₀)))) (congrFun h0 i₀)
    have hvm : (ratSymmJacobian P y)ᵀ *ᵥ u = 0 := by
      ext j; have hj := DFunLike.congr_fun hlin (Pi.single j (1 : ℂ))
      simp only [zero_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply, π,
        ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_eq_mul,
        Matrix.transpose_apply, Pi.zero_apply] at hj ⊢
      exact (Finset.sum_congr rfl fun i _ ↦ by dsimp [u]; ring).trans hj.symm
    rw [← Matrix.det_transpose]; exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu_ne, hvm⟩
  have hΔ_all (y : Fin ℓ → ℂ) : MvPolynomial.eval y (ratSymmClearedJacDet P) = 0 := by
    have : Measure.IsOpenPosMeasure (volume : Measure (Fin ℓ → ℂ)) := inferInstance
    have hW_null : (volume : Measure (Fin ℓ → ℂ)) (ratSymmZeroFreeDom P)ᶜ = 0 :=
      ratSymmZeroFreeDom_eq P ▸ forall_poly_ne_zero_compl_null nullSingletonClass_complex_volume _
        fun i ↦ mul_ne_zero (RatFunc.num_ne_zero (hP i)) (RatFunc.denom_ne_zero (P i))
    have hdens : Dense (ratSymmZeroFreeDom P) := dense_iff_inter_open.mpr fun O hO hOne ↦ by
      by_contra! hdisj
      exact (hO.measure_pos _ hOne).ne' (le_antisymm
        ((measure_mono (t := (ratSymmZeroFreeDom P)ᶜ)
          fun x hx hm ↦ Set.notMem_empty x (hdisj ▸ ⟨hx, hm⟩)).trans hW_null.le)
        bot_le)
    have hZ : IsClosed {z | MvPolynomial.eval z (ratSymmClearedJacDet P) = 0} :=
      (isClosed_singleton (x := (0 : ℂ))).preimage
        (MvPolynomial.continuous_eval (ratSymmClearedJacDet P))
    exact (hZ.closure_eq ▸ closure_mono
      (fun y hy ↦ (eval_ratSymmClearedJacDet P (hW_sub hy)).symm.trans
        (by rw [hdet_W y hy, mul_zero]))
      (hdens.closure_eq ▸ Set.mem_univ y) :
        y ∈ {z | MvPolynomial.eval z (ratSymmClearedJacDet P) = 0})
  exact fun y₀ hy₀ ↦ not_locallyIdentifiableAt_of_det_jacobian_eq_zero
    (isOpen_forall_poly_ne_zero fun i ↦ (P i).denom) (ratSymmMap_contDiffOn P)
    (fun x hx ↦ ratSymmMap_hasFDerivAt P hx)
    (fun y hy ↦ det_eq_zero_of_eval_cleared_eq_zero hy (hΔ_all y)) hy₀

/-! ### "If" direction (`blowup_if`) and combined equivalence (`blowup_iff`) -/

private lemma exists_elimMatrix_of_rank_eq {ℓ L : ℕ} (M : Matrix (Fin ℓ) (Fin L) ℚ)
    (hrank : M.rank = ℓ) :
    ∃ (c : Fin ℓ ↪ Fin L) (N : Matrix (Fin ℓ) (Fin ℓ) ℤ) (m : ℕ), 0 < m ∧
      N.map ((↑) : ℤ → ℚ) * (M.submatrix id c) = (m : ℚ) • 1 := by
  obtain ⟨r, c, hr⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hrank.ge
  let er : Fin ℓ ≃ Fin ℓ :=
    Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨r.injective, rfl⟩)
  let M₀ : Matrix (Fin ℓ) (Fin ℓ) ℚ := M.submatrix id c
  have hM₀_det : M₀.det ≠ 0 := by
    have hM₀_eq : M₀ = (M.submatrix r c).submatrix er.symm id := by
      ext i j; simp only [M₀, Matrix.submatrix_apply, id_eq]
      change M i (c j) = M (er (er.symm i)) (c j); rw [er.apply_symm_apply]
    rw [hM₀_eq, Matrix.det_permute er.symm]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) hr
  let B := M₀⁻¹; let m : ℕ := ∏ i : Fin ℓ, ∏ j : Fin ℓ, (B i j).den
  have hm_pos : 0 < m := Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ (B i j).pos
  let N : Matrix (Fin ℓ) (Fin ℓ) ℤ := Matrix.of fun i j ↦
    (B i j).num * ∏ p ∈ Finset.univ.erase (i, j), ((B p.1 p.2).den : ℤ)
  have hN_cast (i j : Fin ℓ) : (N i j : ℚ) = (m : ℚ) * B i j := by
    have hs : (m : ℚ) = ((B i j).den : ℚ) *
        ∏ p ∈ Finset.univ.erase (i, j), ((B p.1 p.2).den : ℚ) := by
      rw [show (m : ℚ) = ∏ p : Fin ℓ × Fin ℓ, ((B p.1 p.2).den : ℚ) by
        simp [m, Fintype.prod_prod_type]]
      exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (i, j))).symm
    simp only [N, Matrix.of_apply, Int.cast_mul, Int.cast_prod, Int.cast_natCast, hs]
    rw [← Rat.mul_den_eq_num]; ring
  refine ⟨c, N, m, hm_pos, ?_⟩
  rw [show N.map ((↑) : ℤ → ℚ) = (m : ℚ) • B from Matrix.ext hN_cast, Matrix.smul_mul,
    Matrix.nonsing_inv_mul M₀ (isUnit_iff_ne_zero.mpr hM₀_det)]

private lemma exists_shifted_det_ne_zero_of_orderAt_diag {ℓ : ℕ} (r : Fin ℓ → RatFunc ℂ)
    (η₀ : Fin ℓ → ℂ) (m : ℕ) (hm_pos : 0 < m) (hr_ne : ∀ i, r i ≠ 0)
    (hr_ord : ∀ i j, orderAt (r i) (η₀ j) = if i = j then (m : ℤ) else 0) (S : Finset ℂ) :
    ∃ t₀ : ℂ, t₀ ≠ 0 ∧ (∀ k : Fin ℓ, η₀ k + t₀ ∉ S) ∧
      Matrix.det (ratSymmJacobian r (fun k ↦ η₀ k + t₀)) ≠ 0 := by
  have hr_off (i j : Fin ℓ) (hij : i ≠ j) :=
    (orderAt_eq_zero_iff (hr_ne i) (η₀ j)).mp (by simp [hr_ord i j, hij])
  have hr_diag (i : Fin ℓ) :
      (r i).denom.eval (η₀ i) ≠ 0 ∧ (r i).num.rootMultiplicity (η₀ i) = m := by
    have h1 : orderAt (r i) (η₀ i) = (m : ℤ) := by simp [hr_ord i i]
    have hd := (orderAt_nonneg_iff (r i) (η₀ i)).mp (by omega)
    exact ⟨hd, by rw [orderAt_def, rootMultiplicity_eq_zero hd] at h1; omega⟩
  have hr_fac (i : Fin ℓ) :
      ∃ q : ℂ[X], q.eval (η₀ i) ≠ 0 ∧ (r i).num = (X - C (η₀ i)) ^ m * q := by
    obtain ⟨q, hq, hnd⟩ := (r i).num.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
      (RatFunc.num_ne_zero (hr_ne i)) (η₀ i)
    rw [(hr_diag i).2] at hq; exact ⟨q, fun h0 ↦ hnd (dvd_iff_isRoot.mpr h0), hq⟩
  choose q hq_ne hq_eq using hr_fac
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos hm_pos).symm⟩
  let g (i : Fin ℓ) (z : ℂ) := (r i).num.eval z / (r i).denom.eval z
  let g' (i : Fin ℓ) (z : ℂ) := ((r i).num.derivative.eval z * (r i).denom.eval z -
    (r i).num.eval z * (r i).denom.derivative.eval z) / ((r i).denom.eval z) ^ 2
  let u (i : Fin ℓ) (t : ℂ) := (q i).eval (η₀ i + t) / (r i).denom.eval (η₀ i + t)
  let v (i : Fin ℓ) (t : ℂ) :=
    ((((m' + 1 : ℕ) : ℂ) * (q i).eval (η₀ i + t) + t * (q i).derivative.eval (η₀ i + t)) *
        (r i).denom.eval (η₀ i + t) -
      (t * (q i).eval (η₀ i + t)) * (r i).denom.derivative.eval (η₀ i + t)) /
      ((r i).denom.eval (η₀ i + t)) ^ 2
  have hg_diag (i : Fin ℓ) (t : ℂ) : g i (η₀ i + t) = t ^ (m' + 1) * u i t := by
    simp [g, u, hq_eq i, eval_mul, eval_pow, mul_div_assoc]
  have hg'_diag (i : Fin ℓ) (t : ℂ) : g' i (η₀ i + t) = t ^ m' * v i t := by
    have hnum_ev : (r i).num.eval (η₀ i + t) = t ^ m' * (t * (q i).eval (η₀ i + t)) := by
      rw [hq_eq i]; simp [pow_succ']; ring
    have hder : (r i).num.derivative = (X - C (η₀ i)) ^ m' *
        (C ((m' + 1 : ℕ) : ℂ) * q i + (X - C (η₀ i)) * (q i).derivative) := by
      rw [hq_eq i, derivative_mul, derivative_pow, derivative_X_sub_C, mul_one,
        show m' + 1 - 1 = m' from rfl]; simp [pow_succ']; ring
    have hder_ev : (r i).num.derivative.eval (η₀ i + t) = t ^ m' *
        (((m' + 1 : ℕ) : ℂ) * (q i).eval (η₀ i + t) + t * (q i).derivative.eval (η₀ i + t)) := by
      rw [hder]; simp [eval_mul, eval_pow, eval_add]
    simp only [g', v, hnum_ev, hder_ev]; ring
  let A (t : ℂ) : Matrix (Fin ℓ) (Fin ℓ) ℂ := Matrix.of fun i j ↦
    if j = i then (∏ k ∈ Finset.univ.erase i, g i (η₀ k + t)) * v i t
    else t * u i t * (∏ k ∈ (Finset.univ.erase j).erase i, g i (η₀ k + t)) * g' i (η₀ j + t)
  have hJs_eq (t : ℂ) : ratSymmJacobian r (fun k ↦ η₀ k + t) = t ^ m' • A t := by
    ext i j; simp only [ratSymmJacobian_apply, Matrix.smul_apply, smul_eq_mul, A, Matrix.of_apply]
    split_ifs with hij
    · subst hij; change (∏ k ∈ Finset.univ.erase j, g j (η₀ k + t)) * g' j (η₀ j + t) = _
      rw [hg'_diag]; ring
    · change (∏ k ∈ Finset.univ.erase j, g i (η₀ k + t)) * g' i (η₀ j + t) = _
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ i⟩),
        hg_diag, pow_succ']; ring
  have hA_cont : ContinuousAt (fun t : ℂ ↦ Matrix.det (A t)) 0 := by
    have hr_den0 (i k : Fin ℓ) : (r i).denom.eval (η₀ k) ≠ 0 := by
      by_cases hik : i = k <;> [exact hik ▸ (hr_diag i).1; exact (hr_off i k hik).2]
    have hpc (p : ℂ[X]) (k : Fin ℓ) : ContinuousAt (fun t : ℂ ↦ p.eval (η₀ k + t)) 0 :=
      (p.continuous.comp (continuous_const.add continuous_id)).continuousAt
    have hgc (i k : Fin ℓ) : ContinuousAt (fun t : ℂ ↦ g i (η₀ k + t)) 0 :=
      (hpc _ k).div (hpc _ k) (by simpa using hr_den0 i k)
    have hAe (i j : Fin ℓ) : ContinuousAt (fun t : ℂ ↦ A t i j) 0 := by
      by_cases hij : j = i
      · simp only [A, Matrix.of_apply, hij, ↓reduceIte]
        exact (tendsto_finsetProd _ fun k _ ↦ hgc i k).mul
          (((((continuousAt_const.mul (hpc _ i)).add
            (continuousAt_id.mul (hpc _ i))).mul (hpc _ i)).sub
            ((continuousAt_id.mul (hpc _ i)).mul (hpc _ i))).div ((hpc _ i).pow 2)
            (by simpa using pow_ne_zero 2 (hr_diag i).1))
      · simp only [A, Matrix.of_apply, hij, ↓reduceIte]
        exact ((continuousAt_id.mul ((hpc _ i).div (hpc _ i) (by simpa using (hr_diag i).1))).mul
          (tendsto_finsetProd _ fun k _ ↦ hgc i k)).mul ((((hpc _ j).mul (hpc _ j)).sub
          ((hpc _ j).mul (hpc _ j))).div ((hpc _ j).pow 2)
          (by simpa using pow_ne_zero 2 (hr_den0 i j)))
    simp only [Matrix.det_apply']
    exact tendsto_finsetSum _ fun σ _ ↦ continuousAt_const.mul
      (tendsto_finsetProd _ fun i _ ↦ hAe (σ i) i)
  have hA0_det : Matrix.det (A 0) ≠ 0 := by
    have hdiag : A 0 = Matrix.diagonal fun i ↦ (∏ k ∈ Finset.univ.erase i, g i (η₀ k)) * v i 0 :=
      Matrix.ext fun i j ↦ by by_cases hij : j = i <;>
        [(subst hij; simp [A]); simp [A, hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]]
    rw [hdiag, Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ mul_ne_zero (Finset.prod_ne_zero_iff.mpr
      fun k hk ↦ div_ne_zero (hr_off i k (Finset.mem_erase.mp hk).1.symm).1
        (hr_off i k (Finset.mem_erase.mp hk).1.symm).2) ?_
    have hv0 : v i 0 = (((m' + 1 : ℕ) : ℂ) * (q i).eval (η₀ i)) / (r i).denom.eval (η₀ i) := by
      have hd := (hr_diag i).1; simp only [v, add_zero, zero_mul, sub_zero]; field_simp [hd]
    rw [hv0]; exact div_ne_zero
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m')) (hq_ne i)) (hr_diag i).1
  have hnear_avoid : ∀ᶠ t : ℂ in nhds 0, ∀ k : Fin ℓ, ∀ s ∈ S, η₀ k ≠ s → η₀ k + t ≠ s := by
    rw [Filter.eventually_all]; intro k; rw [Filter.eventually_all_finset]; intro s _
    exact if hne : η₀ k = s then Filter.Eventually.of_forall fun _ h ↦ absurd hne h
      else ((continuous_const.add continuous_id).continuousAt.eventually_ne
        (by simpa using hne)).mono fun _ h _ ↦ h
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp ((hA_cont.eventually_ne hA0_det).and hnear_avoid)
  let t₀ : ℂ := ((δ / 2 : ℝ) : ℂ)
  have ht₀_ne : t₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hδ_pos).ne'
  obtain ⟨ht₀_detA, ht₀_avoid⟩ := hδ (by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos)
  refine ⟨t₀, ht₀_ne,
    fun k hk ↦ ht₀_avoid k _ hk (fun h ↦ ht₀_ne (by simpa using h.symm)) rfl, ?_⟩
  rw [hJs_eq t₀, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ht₀_ne)) ht₀_detA

private lemma exists_det_ne_zero_of_orderMatrix_rank_eq {ℓ L : ℕ} (P : Fin ℓ → RatFunc ℂ)
    (η : Fin L → ℂ) (hP : ∀ i, P i ≠ 0)
    (hcover : ∀ i (z : ℂ), orderAt (P i) z ≠ 0 → z ∈ Set.range η)
    (hrank : (orderMatrix P η).rank = ℓ) :
    ∃ y₀ ∈ ratSymmRegDom P, Matrix.det (ratSymmJacobian P y₀) ≠ 0 := by
  obtain ⟨c, N, m, hm_pos, hNM⟩ := exists_elimMatrix_of_rank_eq (orderMatrix P η) hrank
  let η₀ : Fin ℓ → ℂ := η ∘ c; let r (i : Fin ℓ) : RatFunc ℂ := ∏ k : Fin ℓ, (P k) ^ (N i k)
  have hr_ne (i : Fin ℓ) : r i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ zpow_ne_zero _ (hP k)
  have hr_ord (i j : Fin ℓ) : orderAt (r i) (η₀ j) = if i = j then (m : ℤ) else 0 := by
    dsimp only [r]; rw [orderAt_prod _ _ fun k _ ↦ zpow_ne_zero _ (hP k)]
    simp_rw [orderAt_zpow]; apply Int.cast_injective (α := ℚ)
    have hq := congr_arg (fun M : Matrix (Fin ℓ) (Fin ℓ) ℚ ↦ M i j) hNM
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
      orderMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero] at hq
    split_ifs with h <;> simpa [η₀, h] using hq
  obtain ⟨t₀, _, hy₀_avoid, hdet_Js⟩ :=
    exists_shifted_det_ne_zero_of_orderAt_diag r η₀ m hm_pos hr_ne hr_ord (Finset.univ.image η)
  let y₀ : Fin ℓ → ℂ := fun k ↦ η₀ k + t₀
  have hy₀_nz (i k : Fin ℓ) : (P i).num.eval (y₀ k) ≠ 0 ∧ (P i).denom.eval (y₀ k) ≠ 0 := by
    refine (orderAt_eq_zero_iff (hP i) (y₀ k)).mp ?_
    by_contra h0; obtain ⟨a, ha⟩ := hcover i (y₀ k) h0
    exact hy₀_avoid k (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
  have hy₀_regP : y₀ ∈ ratSymmRegDom P := fun i k ↦ (hy₀_nz i k).2
  have hy₀_regr : y₀ ∈ ratSymmRegDom r := fun i k ↦
    (ratFunc_prod_zpow_eval P hP (N i) fun j ↦ hy₀_nz j k).1
  let Ψ (w : Fin ℓ → ℂ) (i : Fin ℓ) : ℂ := ∏ k : Fin ℓ, (w k) ^ (N i k)
  have hs_eq : ∀ y ∈ ratSymmZeroFreeDom P, ratSymmMap r y = Ψ (ratSymmMap P y) :=
    fun y hy ↦ funext fun i ↦ by
      dsimp only [r, Ψ]; simp only [ratSymmMap_apply]
      have hfac (j : Fin ℓ) := (ratFunc_prod_zpow_eval P hP (N i) fun k ↦ hy k j).2
      rw [Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_comm]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [Finset.prod_zpow]
  let π (k : Fin ℓ) := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ℓ ↦ ℂ) k
  have hΨ_diff : DifferentiableAt ℂ Ψ (ratSymmMap P y₀) := differentiableAt_pi.mpr fun i ↦
    (HasFDerivAt.finsetProd (u := Finset.univ) fun k _ ↦
      ((π k).differentiableAt.zpow (Or.inl (show π k (ratSymmMap P y₀) ≠ 0 by
        simp only [π, ContinuousLinearMap.proj_apply, ratSymmMap_apply]
        exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
          div_ne_zero (hy₀_nz k j).1 (hy₀_nz k j).2))).hasFDerivAt).differentiableAt
  have hW_open : IsOpen (ratSymmZeroFreeDom P) := by
    rw [ratSymmZeroFreeDom_eq]; exact isOpen_forall_poly_ne_zero _
  have hs_comp :=
    (hΨ_diff.hasFDerivAt.comp y₀ (ratSymmMap_hasFDerivAt P hy₀_regP)).congr_of_eventuallyEq
      (Filter.Eventually.mono (hW_open.mem_nhds hy₀_nz) hs_eq)
  have hdetP : Matrix.det (ratSymmJacobian P y₀) ≠ 0 := fun h0 ↦ by
    obtain ⟨w, hw_ne, hw_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := DFunLike.congr_fun ((ratSymmMap_hasFDerivAt r hy₀_regr).unique hs_comp) w
    simp only [LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.comp_apply,
      Matrix.mulVecLin_apply, hw_zero, map_zero] at h1
    exact hw_ne (by rw [← Matrix.one_mulVec w,
      ← Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_Js),
      ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero])
  exact ⟨y₀, hy₀_regP, hdetP⟩

/-- "If" direction of Theorem `blowup`: if `(orderMatrix P η).rank = ℓ`, then `ratSymmMap P` is
locally identifiable at some point of `ratSymmRegDom P` and Lebesgue-a.e. on `Fin ℓ → ℂ`. -/
theorem blowup_if {ℓ L : ℕ} (P : Fin ℓ → RatFunc ℂ) (η : Fin L → ℂ)
    (hP : ∀ i, P i ≠ 0) (hcover : ∀ i (z : ℂ), orderAt (P i) z ≠ 0 → z ∈ Set.range η)
    (hrank : (orderMatrix P η).rank = ℓ) :
    (∃ y₀ ∈ ratSymmRegDom P, LocallyIdentifiableAt (ratSymmMap P) y₀) ∧
      ∀ᵐ y ∂(volume : Measure (Fin ℓ → ℂ)), LocallyIdentifiableAt (ratSymmMap P) y := by
  obtain ⟨y₀, hy₀_reg, hy₀_det⟩ := exists_det_ne_zero_of_orderMatrix_rank_eq P η hP hcover hrank
  exact ⟨⟨y₀, hy₀_reg, locallyIdentifiableAt_ratSymmMap_of_det_ne_zero P hy₀_reg hy₀_det⟩,
    ae_locallyIdentifiableAt_ratSymmMap nullSingletonClass_complex_volume P
      (ratSymmClearedJacDet_ne_zero_of_det_ne_zero P hy₀_reg hy₀_det)⟩

/-- Theorem `blowup` (`Jac-cond`): `ratSymmMap P` is locally identifiable at some regular point
(equivalently, Lebesgue-a.e. on `Fin ℓ → ℂ`) if and only if `(orderMatrix P η).rank = ℓ`. -/
theorem blowup_iff {ℓ L : ℕ} (P : Fin ℓ → RatFunc ℂ) (η : Fin L → ℂ)
    (hP : ∀ i, P i ≠ 0) (hcover : ∀ i (z : ℂ), orderAt (P i) z ≠ 0 → z ∈ Set.range η) :
    ((orderMatrix P η).rank = ℓ ↔
        ∃ y₀ ∈ ratSymmRegDom P, LocallyIdentifiableAt (ratSymmMap P) y₀) ∧
      ((orderMatrix P η).rank = ℓ ↔
        ∀ᵐ y ∂(volume : Measure (Fin ℓ → ℂ)), LocallyIdentifiableAt (ratSymmMap P) y) := by
  have : Measure.IsOpenPosMeasure (volume : Measure (Fin ℓ → ℂ)) := inferInstance
  have hlt (h : (orderMatrix P η).rank ≠ ℓ) := lt_of_le_of_ne (Matrix.rank_le_height _) h
  refine ⟨⟨fun h ↦ (blowup_if P η hP hcover h).1, fun ⟨y₀, hy₀, hloc⟩ ↦ by_contra fun hne ↦
      blowup_only_if P η hP hcover (hlt hne) y₀ hy₀ hloc⟩,
    ⟨fun h ↦ (blowup_if P η hP hcover h).2, fun hae ↦ by_contra fun hne ↦ by
      obtain ⟨y₀, hy₀, hloc⟩ := ((ae_mem_ratSymmRegDom nullSingletonClass_complex_volume P).and
        hae).exists
      exact blowup_only_if P η hP hcover (hlt hne) y₀ hy₀ hloc⟩⟩

/-! ### Real-coefficient rational symmetric maps (`blowup_real_ae`, `blowup_real_iff`) -/

/-- Canonical embedding of real univariate rational functions `ℝ⟮X⟯` into `ℂ⟮X⟯`. -/
def ratFuncOfReal : RatFunc ℝ →+* RatFunc ℂ :=
  RatFunc.mapRingHom (Polynomial.mapRingHom Complex.ofRealHom)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ Complex.ofReal_injective))

private lemma mvPoly_map_aeval_X {K L : Type*} [CommRing K] [CommRing L] {ℓ : ℕ}
    (φ : K →+* L) (p : K[X]) (j : Fin ℓ) :
    MvPolynomial.map φ (aeval (MvPolynomial.X j) p) = aeval (MvPolynomial.X j) (p.map φ) := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => simp [map_add, hp, hq] | monomial n a => simp

private lemma map_ratSymmClearedJacDet_ofReal {ℓ : ℕ} (P : Fin ℓ → RatFunc ℝ) :
    MvPolynomial.map Complex.ofRealHom (ratSymmClearedJacDet P) =
      ratSymmClearedJacDet (fun i ↦ ratFuncOfReal (P i)) := by
  rw [ratSymmClearedJacDet, RingHom.map_det, ratSymmClearedJacDet]; congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ratSymmClearedJacPoly, Matrix.of_apply,
    map_mul, map_prod, mvPoly_map_aeval_X, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.derivative_map, ratFuncOfReal, RatFunc.num_mapRingHom, RatFunc.denom_mapRingHom]

/-- Real-coefficient corollary of Theorem `blowup`: if `P : Fin ℓ → ℝ⟮X⟯` has nonzero entries and
the complex order matrix of `fun i ↦ ratFuncOfReal (P i)` has full rank `ℓ`, then `ratSymmMap P`
is Lebesgue-a.e. locally identifiable on `Fin ℓ → ℝ`. -/
theorem blowup_real_ae {ℓ L : ℕ} (P : Fin ℓ → RatFunc ℝ) (η : Fin L → ℂ)
    (hP : ∀ i, P i ≠ 0)
    (hcover : ∀ i (z : ℂ), orderAt (ratFuncOfReal (P i)) z ≠ 0 → z ∈ Set.range η)
    (hrank : (orderMatrix (fun i ↦ ratFuncOfReal (P i)) η).rank = ℓ) :
    ∀ᵐ y ∂(volume : Measure (Fin ℓ → ℝ)), LocallyIdentifiableAt (ratSymmMap P) y := by
  let Pℂ := fun i ↦ ratFuncOfReal (P i)
  obtain ⟨y₀, hy₀_reg, hy₀_det⟩ := exists_det_ne_zero_of_orderMatrix_rank_eq Pℂ η
    (fun i ↦ (map_ne_zero ratFuncOfReal).mpr (hP i)) hcover hrank
  exact ae_locallyIdentifiableAt_ratSymmMap inferInstance P fun h0 ↦
    ratSymmClearedJacDet_ne_zero_of_det_ne_zero Pℂ hy₀_reg hy₀_det
      (by rw [← map_ratSymmClearedJacDet_ofReal P, h0, map_zero])

/-- Equivalence version of `blowup_real_ae` over `ℝ`. -/
theorem blowup_real_iff {ℓ L : ℕ} (P : Fin ℓ → RatFunc ℝ) (η : Fin L → ℂ)
    (hP : ∀ i, P i ≠ 0)
    (hcover : ∀ i (z : ℂ), orderAt (ratFuncOfReal (P i)) z ≠ 0 → z ∈ Set.range η) :
    (orderMatrix (fun i ↦ ratFuncOfReal (P i)) η).rank = ℓ ↔
      ∀ᵐ y ∂(volume : Measure (Fin ℓ → ℝ)), LocallyIdentifiableAt (ratSymmMap P) y := by
  let Pℂ := fun i ↦ ratFuncOfReal (P i)
  refine ⟨blowup_real_ae P η hP hcover, fun hae ↦ by_contra fun hne ↦ ?_⟩
  have hlt := lt_of_le_of_ne (Matrix.rank_le_height (orderMatrix Pℂ η)) hne
  have hΔℂ_zero : ratSymmClearedJacDet Pℂ = 0 := by_contra fun hΔℂ_ne ↦ by
    have : Measure.IsOpenPosMeasure (volume : Measure (Fin ℓ → ℂ)) := inferInstance
    obtain ⟨y₁, hy₁_reg, hy₁_loc⟩ :=
      ((ae_mem_ratSymmRegDom nullSingletonClass_complex_volume Pℂ).and
        (ae_locallyIdentifiableAt_ratSymmMap nullSingletonClass_complex_volume Pℂ hΔℂ_ne)).exists
    exact blowup_only_if Pℂ η (fun i ↦ (map_ne_zero ratFuncOfReal).mpr (hP i))
      hcover hlt y₁ hy₁_reg hy₁_loc
  have hdet_real (y : Fin ℓ → ℝ) (hy : y ∈ ratSymmRegDom P) :
      Matrix.det (ratSymmJacobian P y) = 0 :=
    det_eq_zero_of_eval_cleared_eq_zero hy (Complex.ofReal_eq_zero.mp (by
      rw [← Complex.coe_algebraMap]
      change Complex.ofRealHom (MvPolynomial.eval₂ (RingHom.id ℝ) y (ratSymmClearedJacDet P)) = 0
      rw [MvPolynomial.hom_eval₂, RingHom.comp_id, ← MvPolynomial.eval_map,
        map_ratSymmClearedJacDet_ofReal, hΔℂ_zero, map_zero]))
  obtain ⟨y₀, hy₀, hloc⟩ := ((ae_mem_ratSymmRegDom inferInstance P).and hae).exists
  exact not_locallyIdentifiableAt_of_det_jacobian_eq_zero
    (isOpen_forall_poly_ne_zero fun i ↦ (P i).denom) (ratSymmMap_contDiffOn P)
    (fun x hx ↦ ratSymmMap_hasFDerivAt P hx) hdet_real hy₀ hloc

end Papers.arxiv_2310_09397
