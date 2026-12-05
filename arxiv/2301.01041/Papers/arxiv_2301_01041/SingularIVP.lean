module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Werner M. Seiler, Matthias Seiss, "On the
   Numerical Integration of Singular Initial and Boundary Value Problems for Generalised
   Lane-Emden and Thomas-Fermi Equations", arXiv:2301.01041, https://arxiv.org/abs/2301.01041.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.UniformOn
import TauCeti.Analysis.Calculus.Hadamard
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.LyapunovPerron.Local
import TauCeti.Analysis.ODE.Regularity

/-!
# Singular Initial Value Problems: First-Order Hurwitz Systems and Theorem 1

Smooth existence, uniqueness, and first-derivative relations for semi-linear first-order and
second-order singular initial value problems under standard Lean axioms.

Given a scalar coefficient `g : ℝ → ℝ` with a simple zero `g(y) = 0` (`g'(y) ≠ 0`), this module
establishes:

1. **First-order Hurwitz singular systems**: for `g(x) • u'(x) = F(x, u(x))` with `u(y) = u₀` on a
   finite-dimensional real normed space `E`, when `g` and `F` are smooth on open neighborhoods of
   `y` and `(y, u₀)`, `g(y) = 0`, `F(y, u₀) = 0`, `g'(y) > 0`, and the vertical Jacobian
   `D_u F(y, u₀)` is Hurwitz stable, there exists a smooth solution whose germ at `y` is unique
   among all `C¹` solutions, constructed geometrically as the smooth local unstable manifold of the
   associated autonomous vector field on `ℝ × E`.
2. **Semi-linear second-order singular initial value problems**: for
   `g(x) * u''(x) = f(x, u(x), u'(x))` with `u(y) = u₀`, `u'(y) = u₁`, when `g(y) = 0`,
   `f(y, u₀, u₁) = 0`, `g'(y) ≠ 0`, `∂_{u'} f(y, u₀, u₁) ≠ 0`, and
   `g'(y) * ∂_{u'} f(y, u₀, u₁) < 0`, there exists a smooth solution whose germ at `y` is unique
   among all `C²` solutions (with a vector-valued generalization for Hurwitz `D_{u'} f`).

Unstable-manifold tangency, parametric projected-Vessiot trajectories, and coupled radial
Lane–Emden reductions are built on top of these results in
`Papers/arxiv_2301_01041/SingularIVPGeometry.lean`.

## Main declarations

* `Papers.arxiv_2301_01041.exists_smooth_hadamard_factor_scalar`: local smooth Hadamard
  factorization `g(x) = (x - y) * g₁(x)` with `g₁(y) = g'(y)`.
* `Papers.arxiv_2301_01041.isHurwitzStable_smul_id_of_neg`: Hurwitz stability of negative scalar
  multiples of the identity operator.
* `Papers.arxiv_2301_01041.exists_unique_contDiffOn_singularFirstOrderIVP`,
  `Papers.arxiv_2301_01041.exists_unique_smooth_singularFirstOrderIVP`,
  `Papers.arxiv_2301_01041.deriv_singularFirstOrderIVP`: local and global smooth existence, `C¹`
  germ uniqueness, and first-derivative relation for first-order Hurwitz singular systems.
* `Papers.arxiv_2301_01041.exists_unique_contDiffOn_vectorSecondOrderIVP`,
  `Papers.arxiv_2301_01041.exists_unique_contDiffOn_semilinearSecondOrderIVP`,
  `Papers.arxiv_2301_01041.exists_unique_smooth_semilinearSecondOrderIVP`,
  `Papers.arxiv_2301_01041.thm_exunisql2`: vector and scalar semi-linear second-order singular
  initial value problems.

## Source correspondence

* `main.tex`, Section 2, Theorem 1 (`\label{thm:exunisql2}`,
  lines 335–341): `exists_unique_contDiffOn_semilinearSecondOrderIVP`,
  `exists_unique_smooth_semilinearSecondOrderIVP`, `thm_exunisql2`.
* `main.tex`, Section 2, Remark 2 (lines 370–383):
  `exists_unique_contDiffOn_singularFirstOrderIVP`,
  `exists_unique_smooth_singularFirstOrderIVP`, `deriv_singularFirstOrderIVP`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_01041

open Filter Metric NormedSpace Set Topology
open scoped ContDiff Matrix NNReal

/-! ### 1. Spectral and Exponential-Dichotomy Helpers for Singular Linearizations -/

section LinearAlgebraHelpers

private lemma isHurwitzStable_toMatrix_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (L : E →L[ℝ] E) :
    L.IsHurwitzStable ↔ (LinearMap.toMatrix b b (L : E →ₗ[ℝ] E)).IsHurwitzStable := by
  rw [ContinuousLinearMap.isHurwitzStable_iff, Matrix.isHurwitzStable_iff,
    LinearMap.charpoly_toMatrix (L : E →ₗ[ℝ] E) b]

private lemma isHurwitzStable_smul_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Γ : E →L[ℝ] E} (hΓ : Γ.IsHurwitzStable) {c : ℝ} (hc : 0 < c) :
    (c • Γ).IsHurwitzStable := by
  let b := Module.finBasis ℝ E
  rw [isHurwitzStable_toMatrix_iff b] at hΓ ⊢
  let M := LinearMap.toMatrix b b (Γ : E →ₗ[ℝ] E)
  have hsmul : LinearMap.toMatrix b b ((c • Γ : E →L[ℝ] E) : E →ₗ[ℝ] E) = c • M := by
    ext i j; simp [M]
  change (LinearMap.toMatrix b b ((c • Γ : E →L[ℝ] E) : E →ₗ[ℝ] E)).IsHurwitzStable
  rw [hsmul, Matrix.isHurwitzStable_iff_forall_eigenvector]
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector] at hΓ
  intro z v hv hmv
  have hcℂ : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hmap : ((c • M).map (algebraMap ℝ ℂ)).mulVec v =
      (c : ℂ) • ((M.map (algebraMap ℝ ℂ)).mulVec v) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.coe_algebraMap, Pi.smul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring
  rw [hmap] at hmv
  have hmv' : (M.map (algebraMap ℝ ℂ)).mulVec v = (((c⁻¹ : ℝ) : ℂ) * z) • v := by
    calc (M.map (algebraMap ℝ ℂ)).mulVec v
        = (c : ℂ)⁻¹ • ((c : ℂ) • ((M.map (algebraMap ℝ ℂ)).mulVec v)) := by
            rw [smul_smul, inv_mul_cancel₀ hcℂ, one_smul]
      _ = (c : ℂ)⁻¹ • (z • v) := by rw [hmv]
      _ = (((c⁻¹ : ℝ) : ℂ) * z) • v := by simp [smul_smul]
  have hre : (((c⁻¹ : ℝ) : ℂ) * z).re < 0 := hΓ (((c⁻¹ : ℝ) : ℂ) * z) v hv hmv'
  rw [Complex.re_ofReal_mul] at hre
  exact neg_of_mul_neg_right hre (inv_pos.mpr hc).le

/-- Negative scalar multiples of the identity operator on a finite-dimensional real normed space
are Hurwitz stable. -/
theorem isHurwitzStable_smul_id_of_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {γ : ℝ} (hγ : γ < 0) :
    (γ • ContinuousLinearMap.id ℝ E).IsHurwitzStable := by
  have heq : γ • ContinuousLinearMap.id ℝ E = (-γ) • (-ContinuousLinearMap.id ℝ E) := by
    ext v; simp
  rw [heq]
  exact isHurwitzStable_smul_of_pos ContinuousLinearMap.isHurwitzStable_neg_id (neg_pos.mpr hγ)

/-- Block upper-triangular operator `((v₁, v₂) ↦ (-δ v₁ + δ v₂, Γ₂ v₂))` is Hurwitz stable
whenever `δ > 0` and `Γ₂` is Hurwitz stable. -/
theorem isHurwitzStable_blockUpperTriangular {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {δ : ℝ} {Γ₂ : E →L[ℝ] E}
    (hδ : 0 < δ) (hΓ₂ : Γ₂.IsHurwitzStable) :
    (ContinuousLinearMap.prod
      ((-δ) • ContinuousLinearMap.fst ℝ E E + δ • ContinuousLinearMap.snd ℝ E E)
      (Γ₂.comp (ContinuousLinearMap.snd ℝ E E))).IsHurwitzStable := by
  let b := Module.finBasis ℝ E
  let bp := b.prod b
  let L : (E × E) →L[ℝ] (E × E) := ContinuousLinearMap.prod
    ((-δ) • ContinuousLinearMap.fst ℝ E E + δ • ContinuousLinearMap.snd ℝ E E)
    (Γ₂.comp (ContinuousLinearMap.snd ℝ E E))
  rw [isHurwitzStable_toMatrix_iff bp L, Matrix.isHurwitzStable_iff_forall_eigenvector]
  have hΓ₂_mat : (LinearMap.toMatrix b b (Γ₂ : E →ₗ[ℝ] E)).IsHurwitzStable :=
    (isHurwitzStable_toMatrix_iff b Γ₂).mp hΓ₂
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector] at hΓ₂_mat
  let M₂ := LinearMap.toMatrix b b (Γ₂ : E →ₗ[ℝ] E)
  let M := LinearMap.toMatrix bp bp (L : (E × E) →ₗ[ℝ] (E × E))
  have hM_inr (i j : Fin (Module.finrank ℝ E)) :
      M (Sum.inr i) (Sum.inl j) = 0 ∧ M (Sum.inr i) (Sum.inr j) = M₂ i j :=
    ⟨by simp [M, bp, L, LinearMap.toMatrix_apply],
      by simp [M, M₂, bp, L, LinearMap.toMatrix_apply]⟩
  have hM_inl (i j : Fin (Module.finrank ℝ E)) :
      M (Sum.inl i) (Sum.inl j) = -(if i = j then δ else 0) := by
    simp [M, bp, L, LinearMap.toMatrix_apply, Finsupp.single_apply, eq_comm]
  intro z v hv hmv
  by_cases hv₂ : (fun i ↦ v (Sum.inr i)) = 0
  · have hv₂_pt (i : Fin (Module.finrank ℝ E)) : v (Sum.inr i) = 0 := congrFun hv₂ i
    obtain ⟨i, hi⟩ : ∃ i, v (Sum.inl i) ≠ 0 := by
      by_contra h0; push Not at h0
      exact hv (funext fun s ↦ Sum.casesOn s h0 hv₂_pt)
    have hrow := congrFun hmv (Sum.inl i)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply, Pi.smul_apply,
      smul_eq_mul, hv₂_pt, mul_zero, Finset.sum_const_zero, add_zero] at hrow
    have hsum : (∑ x, (algebraMap ℝ ℂ) (M (Sum.inl i) (Sum.inl x)) * v (Sum.inl x)) =
        (-δ : ℂ) * v (Sum.inl i) := by
      rw [Finset.sum_eq_single i]
      · simp [hM_inl i i]
      · intro j _ hji; simp [hM_inl i j, Ne.symm hji]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    rw [hsum] at hrow
    have hz : z = (-δ : ℂ) := mul_right_cancel₀ hi hrow.symm
    rw [hz]; simp [hδ]
  · refine hΓ₂_mat z (fun i ↦ v (Sum.inr i)) hv₂ ?_
    ext i
    have hrow := congrFun hmv (Sum.inr i)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply, Pi.smul_apply,
      smul_eq_mul] at hrow ⊢
    have hzero : (∑ x, (algebraMap ℝ ℂ) (M (Sum.inr i) (Sum.inl x)) * v (Sum.inl x)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [(hM_inr i j).1]
    have heq : (∑ x, (algebraMap ℝ ℂ) (M (Sum.inr i) (Sum.inr x)) * v (Sum.inr x)) =
        ∑ x, (algebraMap ℝ ℂ) (M₂ i x) * v (Sum.inr x) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [(hM_inr i j).2]
    rwa [hzero, zero_add, heq] at hrow

private lemma existsUnique_sub_eq_of_isHurwitzStable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {B : E →L[ℝ] E} (hB : B.IsHurwitzStable)
    (c₀ : E) : ∃! z₀ : E, z₀ - B z₀ = c₀ := by
  let T : E →ₗ[ℝ] E := LinearMap.id - (B : E →ₗ[ℝ] E)
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hBv : B v = v := (sub_eq_zero.mp hv).symm
    let γ : ℝ → E := fun s ↦ Real.exp s • v
    have hsol : ODE.IsLinearSol B 0 γ := ODE.isLinearSol_iff.mpr fun s ↦ by
      simpa only [γ, Pi.zero_apply, add_zero, map_smul, hBv] using
        (Real.hasDerivAt_exp s).smul_const v
    obtain ⟨K, α, hK, hα, hdecay⟩ := hB.exists_exp_decay
    have hexp_eq : Real.exp K • v = NormedSpace.exp (K • B) v := by
      simpa [γ] using ODE.eq_exp_smul_of_isLinearSol_zero hsol K 0
    have hnorm : Real.exp K * ‖v‖ ≤ K * ‖v‖ := by
      calc Real.exp K * ‖v‖ = ‖Real.exp K • v‖ := by
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos K).le]
        _ = ‖NormedSpace.exp (K • B) v‖ := by rw [hexp_eq]
        _ ≤ ‖NormedSpace.exp (K • B)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ K * Real.exp (-α * K) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (hdecay K hK.le) (norm_nonneg v)
        _ ≤ K * 1 * ‖v‖ := by gcongr; exact Real.exp_le_one_iff.mpr (by nlinarith)
        _ = K * ‖v‖ := by ring
    exact norm_le_zero_iff.mp (by nlinarith [Real.add_one_le_exp K, norm_nonneg v])
  exact Function.Bijective.existsUnique ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩ c₀

private lemma singularGraphLinearOp_dichotomy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {B : E →L[ℝ] E} (hB : B.IsHurwitzStable) {c₀ z₀ : E}
    (hz₀ : z₀ - B z₀ = c₀) :
    let A : (ℝ × E) →L[ℝ] (ℝ × E) := ContinuousLinearMap.prod
      (ContinuousLinearMap.fst ℝ ℝ E)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight c₀ + B.comp (ContinuousLinearMap.snd ℝ ℝ E))
    let P : (ℝ × E) →L[ℝ] (ℝ × E) := ContinuousLinearMap.prod 0
      (ContinuousLinearMap.snd ℝ ℝ E - (ContinuousLinearMap.fst ℝ ℝ E).smulRight z₀)
    IsIdempotentElem P ∧ Commute A P ∧
      ∃ K α : ℝ≥0, 0 < K ∧ 0 < α ∧
        (∀ s : ℝ, 0 ≤ s → ∀ v : ℝ × E,
          ‖NormedSpace.exp (s • A) (P v)‖ ≤ K * Real.exp (-α * s) * ‖v‖) ∧
        (∀ s : ℝ, s ≤ 0 → ∀ v : ℝ × E,
          ‖NormedSpace.exp (s • A) (v - P v)‖ ≤ K * Real.exp (α * s) * ‖v‖) := by
  intro A P
  have hc₀ : c₀ + B z₀ = z₀ := by rw [← hz₀]; abel
  have hA_app (t : ℝ) (w : E) : A (t, w) = (t, t • c₀ + B w) := rfl
  have hP_app (t : ℝ) (w : E) : P (t, w) = (0, w - t • z₀) := rfl
  have hP_idem : IsIdempotentElem P := ContinuousLinearMap.ext fun ⟨t, w⟩ ↦ by
    change P (P (t, w)) = P (t, w); rw [hP_app, hP_app, zero_smul, sub_zero]
  have hAP : Commute A P := ContinuousLinearMap.ext fun ⟨t, w⟩ ↦ by
    change A (P (t, w)) = P (A (t, w))
    rw [hP_app, hA_app, hA_app, hP_app, zero_smul, zero_add, map_sub, map_smul]
    ext
    · rfl
    · simp only [← hz₀, smul_sub]; abel
  have hexp_stable (s : ℝ) (w : E) :
      NormedSpace.exp (s • A) (0, w) = (0, NormedSpace.exp (s • B) w) := by
    let γ : ℝ → ℝ × E := fun τ ↦ (0, NormedSpace.exp (τ • B) w)
    have hsol : ODE.IsLinearSol A 0 γ := ODE.isLinearSol_iff.mpr fun τ ↦ by
      have hdB : HasDerivAt (fun r ↦ NormedSpace.exp (r • B) w)
          (B (NormedSpace.exp (τ • B) w)) τ := by
        simpa [mul_apply_eq_comp] using
          (hasDerivAt_exp_smul_const' B τ).clm_apply (hasDerivAt_const τ w)
      exact (HasDerivAt.prodMk (hasDerivAt_const τ (0 : ℝ)) hdB).congr_deriv
        (by simp [γ, hA_app])
    simpa [γ] using (ODE.eq_exp_smul_of_isLinearSol_zero hsol s 0).symm
  have hexp_unstable (s t : ℝ) :
      NormedSpace.exp (s • A) (t, t • z₀) = Real.exp s • (t, t • z₀) := by
    let γ : ℝ → ℝ × E := fun τ ↦ Real.exp τ • (t, t • z₀)
    have hAz : A (t, t • z₀) = (t, t • z₀) := by rw [hA_app, map_smul, ← smul_add, hc₀]
    have hsol : ODE.IsLinearSol A 0 γ := ODE.isLinearSol_iff.mpr fun τ ↦ by
      simpa only [γ, Pi.zero_apply, add_zero, map_smul, hAz] using
        (Real.hasDerivAt_exp τ).smul_const (t, t • z₀)
    simpa [γ] using (ODE.eq_exp_smul_of_isLinearSol_zero hsol s 0).symm
  obtain ⟨KB, αB, hKB, hαB, hdecayB⟩ := hB.exists_exp_decay
  let α : ℝ≥0 := ⟨min αB 1, le_min hαB.le zero_le_one⟩
  have hα : 0 < α := NNReal.coe_pos.mp (lt_min hαB zero_lt_one)
  let K : ℝ≥0 :=
    ⟨max (KB * ‖P‖) (max ‖ContinuousLinearMap.id ℝ (ℝ × E) - P‖ 1), by positivity⟩
  have hK : 0 < K := NNReal.coe_pos.mp (lt_of_lt_of_le zero_lt_one
    ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨hP_idem, hAP, K, α, hK, hα, ?_, ?_⟩
  · intro s hs v
    have hPv : P v = (0, (P v).2) := by rw [show v = (v.1, v.2) from rfl, hP_app]
    rw [hPv, hexp_stable]
    have hnorm0 : ‖((0 : ℝ), NormedSpace.exp (s • B) (P v).2)‖ =
        ‖NormedSpace.exp (s • B) (P v).2‖ := by simp [Prod.norm_def]
    rw [hnorm0]
    have hα_le : (α : ℝ) ≤ αB := min_le_left _ _
    have hexp_le : Real.exp (-αB * s) ≤ Real.exp (-(α : ℝ) * s) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hPv2 : ‖(P v).2‖ ≤ ‖P‖ * ‖v‖ := (norm_snd_le (P v)).trans (P.le_opNorm v)
    calc ‖NormedSpace.exp (s • B) (P v).2‖
        ≤ ‖NormedSpace.exp (s • B)‖ * ‖(P v).2‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (KB * Real.exp (-αB * s)) * (‖P‖ * ‖v‖) :=
          mul_le_mul (hdecayB s hs) hPv2 (norm_nonneg _) (by positivity)
      _ = (KB * ‖P‖) * Real.exp (-αB * s) * ‖v‖ := by ring
      _ ≤ (K : ℝ) * Real.exp (-(α : ℝ) * s) * ‖v‖ := by gcongr; exact le_max_left _ _
  · intro s hs v
    have hQv : v - P v = (v.1, v.1 • z₀) := by ext <;> simp [P]
    rw [hQv, hexp_unstable, ← hQv, norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le]
    have hα_le : (α : ℝ) ≤ 1 := min_le_right _ _
    have hexp_le : Real.exp s ≤ Real.exp ((α : ℝ) * s) := Real.exp_le_exp.mpr (by nlinarith)
    have hQv_norm : ‖v - P v‖ ≤ ‖ContinuousLinearMap.id ℝ (ℝ × E) - P‖ * ‖v‖ :=
      (ContinuousLinearMap.id ℝ (ℝ × E) - P).le_opNorm v
    calc Real.exp s * ‖v - P v‖
        ≤ Real.exp ((α : ℝ) * s) * (‖ContinuousLinearMap.id ℝ (ℝ × E) - P‖ * ‖v‖) :=
          mul_le_mul hexp_le hQv_norm (norm_nonneg _) (Real.exp_pos _).le
      _ = ‖ContinuousLinearMap.id ℝ (ℝ × E) - P‖ * Real.exp ((α : ℝ) * s) * ‖v‖ := by ring
      _ ≤ (K : ℝ) * Real.exp ((α : ℝ) * s) * ‖v‖ := by
          gcongr; exact (le_max_left _ _).trans (le_max_right _ _)

end LinearAlgebraHelpers

/-! ### 2. Smooth Hadamard Factorizations and First-Order Hurwitz Singular IVPs -/

section FirstOrderSingularIVP

/-- Smooth Hadamard factorization for a scalar function `g` with `g(y) = 0`: on a neighborhood
`(y - r₀, y + r₀)`, `g(x) = (x - y) * g₁(x)` for a globally smooth function `g₁` satisfying
`g₁(y) = g'(y)`. -/
theorem exists_smooth_hadamard_factor_scalar {g : ℝ → ℝ} {Ug : Set ℝ} {y : ℝ}
    (hg : ContDiffOn ℝ ∞ g Ug) (hUg : Ug ∈ 𝓝 y) (hgy : g y = 0) :
    ∃ (g₁ : ℝ → ℝ) (r₀ : ℝ), 0 < r₀ ∧ ContDiff ℝ ∞ g₁ ∧ g₁ y = deriv g y ∧
      ∀ x ∈ Ioo (y - r₀) (y + r₀), g x = (x - y) * g₁ x := by
  obtain ⟨g_ext, hg_ext, -, hgeq⟩ :=
    hg.exists_contDiff_eventuallyEq_of_finiteDimensional (n := (⊤ : ℕ∞)) hUg
  let g₁ : ℝ → ℝ := fun x ↦ hadamardFactor g_ext y x 1
  have hg₁_smooth : ContDiff ℝ ∞ g₁ :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
      (ContDiff.contDiff_hadamardFactor g_ext hg_ext y)
  have hg_ext_y : g_ext y = 0 := hgeq.eq_of_nhds.trans hgy
  have hg₁_y : g₁ y = deriv g y := by
    simp only [g₁, hadamardFactor_self, fderiv_apply_one_eq_deriv]; exact hgeq.deriv_eq
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp hgeq
  refine ⟨g₁, r₀, hr₀, hg₁_smooth, hg₁_y, fun x hx ↦ ?_⟩
  rw [← hball (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
  have hsub := ContDiff.sub_eq_hadamardFactor_apply g_ext (hg_ext.of_le (by simp)) y x
  rw [hg_ext_y, sub_zero, show x - y = (x - y) • (1 : ℝ) by simp, map_smul, smul_eq_mul] at hsub
  exact hsub

private lemma exists_contDiff_one_hadamard_factor_vector {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {u : ℝ → E} {y : ℝ} (hu : ContDiffAt ℝ 2 u y) :
    ∃ v₁ : ℝ → E, ContDiff ℝ 1 v₁ ∧ v₁ y = deriv u y ∧
      ∀ᶠ x in 𝓝 y, u x = u y + (x - y) • v₁ x := by
  obtain ⟨u_ext, hu_ext, -, hueq⟩ := hu.exists_contDiff_eventuallyEq_of_finiteDimensional 2
  let v₁ : ℝ → E := fun x ↦ hadamardFactor u_ext y x 1
  have hv₁_c1 : ContDiff ℝ 1 v₁ :=
    (ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.comp
      (ContDiff.contDiff_hadamardFactor_of_succ 1 u_ext hu_ext y)
  have hv₁_y : v₁ y = deriv u y := by
    simp only [v₁, hadamardFactor_self, fderiv_apply_one_eq_deriv]; exact hueq.deriv_eq
  refine ⟨v₁, hv₁_c1, hv₁_y, ?_⟩
  filter_upwards [hueq] with x hx
  have hsub := ContDiff.sub_eq_hadamardFactor_apply u_ext (hu_ext.of_le (by norm_num)) y x
  rw [hueq.eq_of_nhds, show x - y = (x - y) • (1 : ℝ) by simp, map_smul] at hsub
  rw [← hx, ← sub_eq_iff_eq_add', hsub]

private lemma eq_mul_exp_of_isIntegralCurveOn_Iic {γ₁ : ℝ → ℝ}
    (hγ₁ : ∀ s ∈ Iic (0 : ℝ), HasDerivWithinAt γ₁ (γ₁ s) (Iic 0) s) :
    ∀ s ∈ Iic (0 : ℝ), γ₁ s = γ₁ 0 * Real.exp s := by
  let q : ℝ → ℝ := fun s ↦ Real.exp (-s) * γ₁ s
  have hq : ∀ s ∈ Iic (0 : ℝ), HasDerivWithinAt q 0 (Iic 0) s := fun s hs ↦ by
    have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-s)) (Iic 0) s :=
      ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg).hasDerivWithinAt.congr_deriv
        (by ring)
    exact (hexp.mul (hγ₁ s hs)).congr_deriv (by ring)
  have hconst : ∀ s ∈ Iic (0 : ℝ), q s = q 0 := fun s hs ↦
    (convex_Iic (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun τ hτ ↦ (hq τ hτ).differentiableWithinAt)
      (fun τ hτ ↦ by
        rw [(hq τ hτ).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Iic (0 : ℝ) τ hτ)]
        exact ContinuousLinearMap.ext fun _ ↦ by simp)
      hs (mem_Iic.mpr le_rfl)
  intro s hs
  have hqs := hconst s hs
  dsimp only [q] at hqs
  calc γ₁ s = Real.exp s * (Real.exp (-s) * γ₁ s) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp s * (Real.exp (-0) * γ₁ 0) := by rw [hqs]
    _ = γ₁ 0 * Real.exp s := by simp [mul_comm]

/-- **Open-neighborhood smooth existence and `C¹`-germ uniqueness for first-order Hurwitz singular
initial value problems.** Let `E` be a finite-dimensional real normed space, `g : ℝ → ℝ` be smooth
on an open neighborhood `Ug` of `y` with `g(y) = 0` and `g'(y) > 0`, and `F : ℝ × E → E` be smooth
on an open neighborhood `UF` of `(y, u₀)` with `F(y, u₀) = 0` such that the vertical Jacobian
`D_u F(y, u₀)` is Hurwitz stable. Then there exist `r > 0` and a globally smooth function
`u : ℝ → E` satisfying `u(y) = u₀` and `g(x) • u'(x) = F(x, u(x))` on `(y - r, y + r)`, whose germ
at `y` is unique among all `C¹` solutions. -/
theorem exists_unique_contDiffOn_singularFirstOrderIVP {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {g : ℝ → ℝ} {F : ℝ × E → E}
    {Ug : Set ℝ} {UF : Set (ℝ × E)} {y : ℝ} {u₀ : E}
    (hUg : IsOpen Ug) (hy : y ∈ Ug) (hUF : IsOpen UF) (hyu₀ : (y, u₀) ∈ UF)
    (hg : ContDiffOn ℝ ∞ g Ug) (hF : ContDiffOn ℝ ∞ F UF)
    (hgy : g y = 0) (hF0 : F (y, u₀) = 0) (hδ : 0 < deriv g y)
    (hΓ : (fderiv ℝ (fun u ↦ F (y, u)) u₀).IsHurwitzStable) :
    ∃ r > 0, ∃ u : ℝ → E,
      Ioo (y - r) (y + r) ⊆ Ug ∧
      MapsTo (fun x ↦ (x, u x)) (Ioo (y - r) (y + r)) UF ∧
      ContDiff ℝ ∞ u ∧
      ContDiffOn ℝ ∞ u (Ioo (y - r) (y + r)) ∧
      u y = u₀ ∧
      (∀ x ∈ Ioo (y - r) (y + r), g x • deriv u x = F (x, u x)) ∧
      (∀ u' : ℝ → E, ContDiffAt ℝ 1 u' y → u' y = u₀ →
        (∀ᶠ x in 𝓝 y, g x • deriv u' x = F (x, u' x)) → u' =ᶠ[𝓝 y] u) := by
  obtain ⟨g₁, rg₀, hrg₀, hg₁_smooth, hg₁_y, hg_fac⟩ :=
    exists_smooth_hadamard_factor_scalar hg (hUg.mem_nhds hy) hgy
  have hg₁_pos_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < g₁ (y + t) :=
    (hg₁_smooth.continuous.comp (continuous_const.add continuous_id)).continuousAt.eventually
      (lt_mem_nhds (by simpa [hg₁_y] using hδ))
  obtain ⟨rg₁, hrg₁, hg₁_ball⟩ := Metric.eventually_nhds_iff.mp hg₁_pos_nhds
  let rg := min rg₀ rg₁
  have hrg : 0 < rg := lt_min hrg₀ hrg₁
  have hg_on (t : ℝ) (ht : |t| < rg) : g (y + t) = t * g₁ (y + t) ∧ 0 < g₁ (y + t) := by
    refine ⟨?_, hg₁_ball (by simpa [Real.dist_eq] using ht.trans_le (min_le_right _ _))⟩
    have ht₀ := abs_lt.mp (ht.trans_le (min_le_left _ _))
    simpa using hg_fac (y + t) ⟨by linarith, by linarith⟩
  let shift : ℝ × E → ℝ × E := fun p ↦ (y + p.1, u₀ + p.2)
  have hshift_smooth : ContDiff ℝ ∞ shift :=
    (contDiff_const.add contDiff_fst).prodMk (contDiff_const.add contDiff_snd)
  have hshift_0 : shift 0 = (y, u₀) := by simp [shift]
  let G : ℝ × E → E := fun p ↦ (g₁ (y + p.1))⁻¹ • F (shift p)
  let UG : Set (ℝ × E) := shift ⁻¹' UF ∩ (fun p : ℝ × E ↦ y + p.1) ⁻¹' (g₁ ⁻¹' {0}ᶜ)
  have hU_G_open : IsOpen UG :=
    (hUF.preimage hshift_smooth.continuous).inter
      ((isOpen_compl_singleton.preimage hg₁_smooth.continuous).preimage
        (continuous_const.add continuous_fst))
  have h0_mem_UG : (0 : ℝ × E) ∈ UG := ⟨by simp [shift, hyu₀], by simp [hg₁_y, hδ.ne']⟩
  have hG_on_UG : ContDiffOn ℝ ∞ G UG :=
    (((hg₁_smooth.comp (contDiff_const.add contDiff_fst)).contDiffOn).inv
      fun (p : ℝ × E) (hp : p ∈ UG) ↦ hp.2).smul
      (hF.comp hshift_smooth.contDiffOn inter_subset_left)
  have hG0 : G 0 = 0 := by simp [G, shift, hF0]
  let LF : (ℝ × E) →L[ℝ] E := fderiv ℝ F (y, u₀)
  let Γ : E →L[ℝ] E := fderiv ℝ (fun u ↦ F (y, u)) u₀
  have hF_diff : HasFDerivAt F LF (y, u₀) :=
    ((hF.contDiffAt (hUF.mem_nhds hyu₀)).differentiableAt (by simp)).hasFDerivAt
  have hΓ_eq : Γ = LF.comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    (hF_diff.comp u₀ (hasFDerivAt_prodMk_right y u₀)).fderiv
  let δ := deriv g y
  let B : E →L[ℝ] E := δ⁻¹ • Γ
  let c₀ : E := δ⁻¹ • LF (1, 0)
  have hB : B.IsHurwitzStable := isHurwitzStable_smul_of_pos hΓ (inv_pos.mpr hδ)
  have hG_fderiv : HasFDerivAt G
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight c₀ +
        B.comp (ContinuousLinearMap.snd ℝ ℝ E)) 0 := by
    have hshift_d : HasFDerivAt shift (ContinuousLinearMap.id ℝ (ℝ × E)) 0 := by
      have h1 : HasFDerivAt (fun p : ℝ × E ↦ y + p.1) (ContinuousLinearMap.fst ℝ ℝ E) 0 := by
        simpa using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E)).const_add y
      have h2 : HasFDerivAt (fun p : ℝ × E ↦ u₀ + p.2) (ContinuousLinearMap.snd ℝ ℝ E) 0 := by
        simpa using (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := E)).const_add u₀
      exact (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by ext <;> simp)
    have hF_shift_d : HasFDerivAt (fun p ↦ F (shift p)) LF 0 :=
      (hshift_0.symm ▸ hF_diff : HasFDerivAt F LF (shift 0)).comp 0 hshift_d
    have hg₁_inv_d : DifferentiableAt ℝ (fun p : ℝ × E ↦ (g₁ (y + p.1))⁻¹) 0 :=
      ((hg₁_smooth.comp (contDiff_const.add contDiff_fst)).differentiable (by simp) 0).inv
        (by simpa [hg₁_y] using hδ.ne')
    refine (hg₁_inv_d.hasFDerivAt.smul hF_shift_d).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    have hdecomp : p = p.1 • ((1 : ℝ), (0 : E)) + (0, p.2) := by ext <;> simp
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, shift, Prod.fst_zero,
      Prod.snd_zero, add_zero, hF0, smul_zero, hg₁_y, ContinuousLinearMap.comp_apply, B, c₀, hΓ_eq,
      ContinuousLinearMap.inr_apply]
    change δ⁻¹ • LF p = p.1 • (δ⁻¹ • LF (1, 0)) + δ⁻¹ • LF (0, p.2)
    calc δ⁻¹ • LF p = δ⁻¹ • LF (p.1 • (1, 0) + (0, p.2)) := by rw [← hdecomp]
      _ = p.1 • (δ⁻¹ • LF (1, 0)) + δ⁻¹ • LF (0, p.2) := by
          rw [map_add, map_smul, smul_add, smul_comm δ⁻¹ p.1]
  obtain ⟨z₀, hz₀, -⟩ := existsUnique_sub_eq_of_isHurwitzStable hB c₀
  let A : (ℝ × E) →L[ℝ] (ℝ × E) := ContinuousLinearMap.prod
    (ContinuousLinearMap.fst ℝ ℝ E)
    ((ContinuousLinearMap.fst ℝ ℝ E).smulRight c₀ + B.comp (ContinuousLinearMap.snd ℝ ℝ E))
  let P : (ℝ × E) →L[ℝ] (ℝ × E) := ContinuousLinearMap.prod 0
    (ContinuousLinearMap.snd ℝ ℝ E - (ContinuousLinearMap.fst ℝ ℝ E).smulRight z₀)
  obtain ⟨hP_idem, hAP, K, α, -, hα, hs, hu⟩ := singularGraphLinearOp_dichotomy hB hz₀
  let V : ℝ × E → ℝ × E := fun p ↦ (p.1, G p)
  let N : ℝ × E → ℝ × E := fun p ↦ V p - A p
  have hV_d : HasFDerivAt V A 0 := (hasFDerivAt_fst (𝕜 := ℝ)).prodMk hG_fderiv
  have hN0 : N 0 = 0 := by simp [N, V, hG0]
  have hN_d : HasFDerivAt N (0 : (ℝ × E) →L[ℝ] (ℝ × E)) 0 := by
    simpa only [N, Pi.sub_def, sub_self] using hV_d.sub A.hasFDerivAt
  have hN_on_UG : ContDiffOn ℝ ∞ N UG :=
    (contDiff_fst.contDiffOn.prodMk hG_on_UG).sub A.contDiff.contDiffOn
  let ε : ℝ≥0 := α / (8 * (K + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : 2 * K * (ε * 2) < α := by
    have hαR : (0 : ℝ) < α := hα
    apply NNReal.coe_lt_coe.1; dsimp [ε]
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg α.coe_nonneg K.coe_nonneg]
  have hN_c1 : ContDiffAt ℝ 1 N 0 :=
    (hN_on_UG.contDiffAt (hU_G_open.mem_nhds h0_mem_UG)).of_le (by simp)
  obtain ⟨s_lip, hs_lip, hNs_lip⟩ :=
    (hN_c1.hasStrictFDerivAt hN_d one_ne_zero).exists_lipschitzOnWith_of_nnNorm_lt ε
      (by simpa using hε)
  obtain ⟨r₁, hr₁, hr₁s⟩ := Metric.mem_nhds_iff.mp hs_lip
  obtain ⟨r₀_sm, hr₀_sm, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (hU_G_open.mem_nhds h0_mem_UG)
  have hN_on_ball : ContDiffOn ℝ ∞ N (ball 0 r₀_sm) := hN_on_UG.mono hr₀_sub
  let r₂ := r₀_sm / 2
  have hr₂ : 0 < r₂ := half_pos hr₀_sm
  have hN_unif (n : ℕ) : TauCeti.UniformContDiffOn ℝ n N (closedBall 0 r₂) :=
    ContDiffOn.uniformContDiffOn isOpen_ball (closedBall_subset_ball (half_lt_self hr₀_sm))
      (isCompact_closedBall 0 r₂) (hN_on_ball.of_le (by simp))
  let r_lp := min (r₁ / 2) r₂
  have hr_lp : 0 < r_lp := lt_min (half_pos hr₁) hr₂
  have hN_lip : LipschitzOnWith ε N (closedBall 0 r_lp) :=
    hNs_lip.mono ((closedBall_subset_ball
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁))).trans hr₁s)
  have hsmallR : 2 * (K : ℝ) * ((ε : ℝ) * 2) < α := by exact_mod_cast hsmall
  have hbound_nn : 0 ≤ (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) :=
    div_nonneg K.coe_nonneg
      (by have := (div_lt_one (show (0 : ℝ) < α from hα)).2 hsmallR; linarith)
  obtain ⟨ρ, hρ, hρr⟩ := exists_pos_mul_lt hr_lp ((K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α))
  let Φ := ContinuousLinearMap.localUnstableGraphMap A P N r_lp hs hu hr_lp.le hN_lip hsmall
  have hΦ0 : Φ 0 = 0 :=
    ContinuousLinearMap.localUnstableGraphMap_zero hs hu hr_lp.le hN_lip hsmall hN0
  have hPΦ (z : ℝ × E) : P (Φ z) = Φ z :=
    ContinuousLinearMap.apply_localUnstableGraphMap hs hu hr_lp.le hN_lip hsmall hP_idem hAP z
  have hΦ_fst (z : ℝ × E) : (Φ z).1 = 0 := by
    simpa [P] using congrArg Prod.fst (hPΦ z).symm
  have hΦ_smooth : ContDiffOn ℝ ∞ Φ (ball 0 ρ) := by
    refine contDiffOn_infty.mpr fun n z hz ↦ ?_
    have hz_lt : (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) * ‖z‖ < r_lp :=
      (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le hbound_nn).trans_lt hρr
    have hNn_ball : TauCeti.UniformContDiffOn ℝ n N (ball 0 r_lp) :=
      (hN_unif n).mono (ball_subset_closedBall.trans (closedBall_subset_closedBall
        (min_le_right _ _)))
    exact (ContinuousLinearMap.contDiffAt_localUnstableGraphMap_of_uniformContDiffOn hs hu
      hr_lp.le hN_lip hsmall hN0 hNn_ball hz_lt).contDiffWithinAt
  have hset_eq :
      {z : ℝ × E | (∃ γ : ℝ → ℝ × E, IsIntegralCurveOn γ (fun _ w ↦ V w) (Iic 0) ∧
          γ 0 = z ∧ MapsTo γ (Iic 0) (closedBall 0 r_lp)) ∧
          ‖(ContinuousLinearMap.id ℝ (ℝ × E) - P) z‖ ≤ ρ} =
        (fun v ↦ v + Φ v) ''
          (range (ContinuousLinearMap.id ℝ (ℝ × E) - P) ∩ closedBall 0 ρ) := by
    have hfield : (fun (_ : ℝ) w ↦ A w + N w) = fun (_ : ℝ) w ↦ V w := by funext _ w; simp [N]
    have hraw := ContinuousLinearMap.setOf_exists_isIntegralCurveOn_Iic_mapsTo_closedBall_eq_image
      hs hu hr_lp.le hN_lip hsmall hN0 hP_idem hAP hρr.le
    rwa [hfield] at hraw
  let ξ : ℝ →L[ℝ] (ℝ × E) := ContinuousLinearMap.prod
    (ContinuousLinearMap.id ℝ ℝ) ((ContinuousLinearMap.id ℝ ℝ).smulRight z₀)
  have hQ_apply (z : ℝ × E) : (ContinuousLinearMap.id ℝ (ℝ × E) - P) z = ξ z.1 := by
    ext <;> simp [P, ξ]
  have hQ_ξ (t : ℝ) : (ContinuousLinearMap.id ℝ (ℝ × E) - P) (ξ t) = ξ t := by
    simp [hQ_apply, ξ]
  let rw := min rg (ρ / (‖ξ‖ + 1))
  have hrw : 0 < rw := lt_min hrg (div_pos hρ (by positivity))
  have hξ_lt_ρ {t : ℝ} (ht : |t| < rw) : ‖ξ t‖ < ρ := by
    have ht' : |t| < ρ / (‖ξ‖ + 1) := ht.trans_le (min_le_right _ _)
    calc ‖ξ t‖ ≤ ‖ξ‖ * ‖t‖ := ξ.le_opNorm t
      _ = ‖ξ‖ * |t| := by rw [Real.norm_eq_abs]
      _ ≤ (‖ξ‖ + 1) * |t| := by nlinarith [abs_nonneg t]
      _ < (‖ξ‖ + 1) * (ρ / (‖ξ‖ + 1)) := mul_lt_mul_of_pos_left ht' (by positivity)
      _ = ρ := mul_div_cancel₀ ρ (by positivity)
  let w_loc : ℝ → E := fun t ↦ t • z₀ + (Φ (ξ t)).2
  have hw_pair (t : ℝ) : (t, w_loc t) = ξ t + Φ (ξ t) := by
    ext
    · simp [ξ, hΦ_fst]
    · simp [w_loc, ξ]
  have hw_smooth : ContDiffOn ℝ ∞ w_loc (Ioo (-rw) rw) := by
    have hξ_maps : MapsTo ξ (Ioo (-rw) rw) (ball 0 ρ) := fun t ht ↦
      mem_ball_zero_iff.mpr (hξ_lt_ρ (abs_lt.mpr ht))
    exact ((contDiff_id.smul contDiff_const).contDiffOn).add
      (contDiff_snd.contDiffOn.comp (hΦ_smooth.comp ξ.contDiff.contDiffOn hξ_maps)
        (mapsTo_univ _ _))
  have hw0 : w_loc 0 = 0 := by simp [w_loc, hΦ0]
  have hw_recover {z' : ℝ × E} {t : ℝ} {w_val : E}
      (hv_eq : (fun v ↦ v + Φ v) ((ContinuousLinearMap.id ℝ (ℝ × E) - P) z') = (t, w_val)) :
      w_val = w_loc t := by
    let Q := ContinuousLinearMap.id ℝ (ℝ × E) - P
    have hP_v : Q (Q z' + Φ (Q z')) = Q z' := by
      rw [map_add]
      have hQΦ : Q (Φ (Q z')) = 0 := by
        change Φ (Q z') - P (Φ (Q z')) = 0; rw [hPΦ, sub_self]
      have hQ_idem : Q (Q z') = Q z' := by
        change (z' - P z') - P (z' - P z') = z' - P z'
        have hPP : P (P z') = P z' := DFunLike.congr_fun hP_idem.eq z'
        rw [map_sub, hPP, sub_self, sub_zero]
      rw [hQΦ, hQ_idem, add_zero]
    have happ := congrArg Q hv_eq
    change Q (Q z' + Φ (Q z')) = Q (t, w_val) at happ
    rw [hP_v, hQ_apply] at happ
    have htw : (t, w_val) = ξ t + Φ (ξ t) := by
      have happ' : Q z' = ξ t := by simpa [Q, hQ_apply] using happ
      dsimp only at hv_eq
      change Q z' + Φ (Q z') = (t, w_val) at hv_eq
      rw [happ'] at hv_eq
      exact hv_eq.symm
    rw [← hw_pair t] at htw
    exact (Prod.mk.inj htw).2
  have hw_ode (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo (-rw) rw) : t₀ • deriv w_loc t₀ = G (t₀, w_loc t₀) := by
    have hξ_ρ : ‖ξ t₀‖ ≤ ρ := (hξ_lt_ρ (abs_lt.mpr ht₀)).le
    have hmem_rhs : (t₀, w_loc t₀) ∈ (fun v ↦ v + Φ v) ''
        (range (ContinuousLinearMap.id ℝ (ℝ × E) - P) ∩ closedBall 0 ρ) :=
      ⟨ξ t₀, ⟨⟨ξ t₀, hQ_ξ t₀⟩, mem_closedBall_zero_iff.mpr hξ_ρ⟩, (hw_pair t₀).symm⟩
    rw [← hset_eq] at hmem_rhs
    obtain ⟨⟨γ, hγ, hγ0, hγ_maps⟩, -⟩ := hmem_rhs
    have hγ1_ode : ∀ s ∈ Iic (0 : ℝ), HasDerivWithinAt (fun τ ↦ (γ τ).1) (γ s).1 (Iic 0) s :=
      fun s hs ↦ ((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivWithinAt s
        (hγ s hs)).congr_deriv (by simp [V])
    have hγ1_eq (s : ℝ) (hs : s ∈ Iic (0 : ℝ)) : (γ s).1 = t₀ * Real.exp s := by
      simpa [hγ0] using eq_mul_exp_of_isIntegralCurveOn_Iic hγ1_ode s hs
    have hγ_graph (s₀ : ℝ) (hs₀ : s₀ ∈ Iic (0 : ℝ)) :
        γ s₀ = (t₀ * Real.exp s₀, w_loc (t₀ * Real.exp s₀)) := by
      let γs : ℝ → ℝ × E := fun s ↦ γ (s + s₀)
      have hsub : MapsTo (fun s ↦ s + s₀) (Iic 0) (Iic 0) := fun s hs ↦ by
        change s + s₀ ≤ 0; linarith [mem_Iic.mp hs, mem_Iic.mp hs₀]
      have hγs : IsIntegralCurveOn γs (fun _ w ↦ V w) (Iic 0) := fun s hs ↦ by
        have hcomp := (hγ (s + s₀) (hsub hs)).scomp s
          ((hasDerivWithinAt_id s (Iic 0)).add_const s₀) hsub
        exact hcomp.congr_deriv (one_smul ℝ _)
      have hγs_maps : MapsTo γs (Iic 0) (closedBall 0 r_lp) := fun s hs ↦ hγ_maps (hsub hs)
      have hQ_γs0 : ‖(ContinuousLinearMap.id ℝ (ℝ × E) - P) (γ s₀)‖ ≤ ρ := by
        rw [hQ_apply, hγ1_eq s₀ hs₀, show ξ (t₀ * Real.exp s₀) = Real.exp s₀ • ξ t₀ by
          rw [mul_comm, ← smul_eq_mul, map_smul], norm_smul,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr hs₀)).trans hξ_ρ
      have hmem_s₀ : γ s₀ ∈ {z : ℝ × E |
          (∃ η : ℝ → ℝ × E, IsIntegralCurveOn η (fun _ w ↦ V w) (Iic 0) ∧
            η 0 = z ∧ MapsTo η (Iic 0) (closedBall 0 r_lp)) ∧
          ‖(ContinuousLinearMap.id ℝ (ℝ × E) - P) z‖ ≤ ρ} :=
        ⟨⟨γs, hγs, by simp [γs], hγs_maps⟩, hQ_γs0⟩
      rw [hset_eq] at hmem_s₀
      obtain ⟨v, ⟨⟨z', rfl⟩, -⟩, hv_eq⟩ := hmem_s₀
      have hv_prod : γ s₀ = (t₀ * Real.exp s₀, (γ s₀).2) := by
        ext <;> [exact hγ1_eq s₀ hs₀; rfl]
      rw [hv_prod] at hv_eq ⊢
      exact congrArg (t₀ * Real.exp s₀, ·) (hw_recover hv_eq)
    have hd_ode : HasDerivWithinAt (fun s ↦ (γ s).2) (G (t₀, w_loc t₀)) (Iic 0) 0 := by
      have h0 : HasDerivWithinAt (Prod.snd ∘ γ) (G (t₀, w_loc t₀)) (Iic 0) 0 := by
        simpa [V, hγ0] using
          (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivWithinAt 0
            (hγ 0 (mem_Iic.mpr le_rfl))
      exact h0
    have hw_diff : HasDerivAt w_loc (deriv w_loc t₀) t₀ :=
      ((hw_smooth.contDiffAt (Ioo_mem_nhds ht₀.1 ht₀.2)).differentiableAt (by simp)).hasDerivAt
    have hexp_d : HasDerivAt (fun s : ℝ ↦ t₀ * Real.exp s) t₀ 0 := by
      simpa using (Real.hasDerivAt_exp 0).const_mul t₀
    have hd_chain : HasDerivWithinAt (fun s ↦ w_loc (t₀ * Real.exp s))
        (t₀ • deriv w_loc t₀) (Iic 0) 0 := by
      have hsc : HasDerivAt (w_loc ∘ fun s ↦ t₀ * Real.exp s) (t₀ • deriv w_loc t₀) 0 :=
        (by simpa using hw_diff : HasDerivAt w_loc (deriv w_loc t₀) (t₀ * Real.exp 0)).scomp 0
          hexp_d
      exact hsc.hasDerivWithinAt
    have hd_eq : HasDerivWithinAt (fun s ↦ (γ s).2) (t₀ • deriv w_loc t₀) (Iic 0) 0 :=
      hd_chain.congr (fun s hs ↦ congrArg Prod.snd (hγ_graph s hs))
        (congrArg Prod.snd (hγ_graph 0 (mem_Iic.mpr le_rfl)))
    exact (uniqueDiffOn_Iic (0 : ℝ) 0 (mem_Iic.mpr le_rfl)).eq_deriv _ hd_eq hd_ode
  let u_loc : ℝ → E := fun x ↦ u₀ + w_loc (x - y)
  have hu_loc_smooth : ContDiffOn ℝ ∞ u_loc (Ioo (y - rw) (y + rw)) := by
    refine contDiffOn_const.add (hw_smooth.comp (contDiff_id.sub contDiff_const).contDiffOn ?_)
    intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hu_loc_ode (x : ℝ) (hx : x ∈ Ioo (y - rw) (y + rw)) :
      g x • deriv u_loc x = F (x, u_loc x) := by
    let t := x - y
    have ht : t ∈ Ioo (-rw) rw := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have ht_rg : |t| < rg := (abs_lt.mpr ht).trans_le (min_le_left _ _)
    obtain ⟨hg_t, hg₁_pos⟩ := hg_on t ht_rg
    have hx_eq : y + t = x := by simp [t]
    have hdu : deriv u_loc x = deriv w_loc t := by
      have hw_d : HasDerivAt w_loc (deriv w_loc t) t :=
        ((hw_smooth.contDiffAt (Ioo_mem_nhds ht.1 ht.2)).differentiableAt (by simp)).hasDerivAt
      have hlin : HasDerivAt (fun s : ℝ ↦ s - y) 1 x := by
        simpa using (hasDerivAt_id x).sub_const y
      have hsc : HasDerivAt (w_loc ∘ fun s : ℝ ↦ s - y) ((1 : ℝ) • deriv w_loc t) x :=
        (by simpa [t] using hw_d : HasDerivAt w_loc (deriv w_loc t) (x - y)).scomp x hlin
      exact (hsc.const_add u₀).congr_deriv (one_smul ℝ _) |>.deriv
    have hwt := hw_ode t ht
    dsimp only [G, shift] at hwt
    rw [hdu, ← hx_eq, hg_t, mul_comm t (g₁ (y + t)), mul_smul, hwt,
      smul_inv_smul₀ hg₁_pos.ne']
    simp [u_loc, hx_eq, t]
  let r_cut := rw / 2
  have hr_cut : 0 < r_cut := half_pos hrw
  have hrcut_lt_rw : r_cut < rw := half_lt_self hrw
  have hK_sub : Icc (y - r_cut) (y + r_cut) ⊆ Ioo (y - rw) (y + rw) := fun x hx ↦
    ⟨by linarith [hx.1, hrcut_lt_rw], by linarith [hx.2, hrcut_lt_rw]⟩
  obtain ⟨u, hu_smooth, -, -, -, hu_eq⟩ :=
    hu_loc_smooth.exists_contDiff_eventuallyEq_on_isCompact (n := (⊤ : ℕ∞))
      isCompact_Icc isOpen_Ioo hK_sub
  have hu_nhds_y : u =ᶠ[𝓝 y] u_loc := hu_eq y ⟨by linarith, by linarith⟩
  have huy : u y = u₀ := by rw [hu_nhds_y.eq_of_nhds]; simp [u_loc, hw0]
  obtain ⟨r₁_U, hr₁_U, hr₁U⟩ := Metric.mem_nhds_iff.mp (hUg.mem_nhds hy)
  have hmem_UF : (fun x : ℝ ↦ (x, u x)) ⁻¹' UF ∈ 𝓝 y :=
    (continuous_id.prodMk hu_smooth.continuous).continuousAt.preimage_mem_nhds
      (by simpa [huy] using hUF.mem_nhds hyu₀)
  obtain ⟨r₂_U, hr₂_U, hr₂U⟩ := Metric.mem_nhds_iff.mp hmem_UF
  let r := min r_cut (min r₁_U r₂_U)
  have hr : 0 < r := lt_min hr_cut (lt_min hr₁_U hr₂_U)
  have hr_rcut : r ≤ r_cut := min_le_left _ _
  have hr_r₁ : r ≤ r₁_U := (min_le_right _ _).trans (min_le_left _ _)
  have hr_r₂ : r ≤ r₂_U := (min_le_right _ _).trans (min_le_right _ _)
  have hIoo_ball {s : ℝ} (hr_le : r ≤ s) : Ioo (y - r) (y + r) ⊆ ball y s := fun x hx ↦ by
    rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨r, hr, u, (hIoo_ball hr_r₁).trans hr₁U, fun x hx ↦ hr₂U (hIoo_ball hr_r₂ hx),
    hu_smooth, hu_smooth.contDiffOn, huy, ?_, ?_⟩
  · intro x hx
    have hx_Icc : x ∈ Icc (y - r_cut) (y + r_cut) :=
      ⟨by linarith [hx.1, hr_rcut], by linarith [hx.2, hr_rcut]⟩
    have hux := hu_eq x hx_Icc
    rw [hux.deriv_eq, hux.eq_of_nhds]
    exact hu_loc_ode x (hK_sub hx_Icc)
  · intro u' hu'1 hu'y hu'ode
    let w' : ℝ → E := fun t ↦ u' (y + t) - u₀
    have hw'0 : w' 0 = 0 := by simp [w', hu'y]
    have hw'1 : ContDiffAt ℝ 1 w' 0 := by
      have hu'_at : ContDiffAt ℝ 1 u' (y + 0) := by simpa using hu'1
      exact (hu'_at.comp 0 (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const
    obtain ⟨δ₁, hδ₁, hw'_diff⟩ := Metric.eventually_nhds_iff_ball.mp (hw'1.eventually (by simp))
    have hu'ode_t : ∀ᶠ t in 𝓝 (0 : ℝ), g (y + t) • deriv u' (y + t) = F (y + t, u' (y + t)) :=
      ((continuous_const.add continuous_id).tendsto' 0 y (by simp)).eventually hu'ode
    obtain ⟨δ₂, hδ₂, hw'_ode_ball⟩ := Metric.eventually_nhds_iff_ball.mp hu'ode_t
    have hcont_pair : ContinuousAt (fun t : ℝ ↦ (t, w' t)) 0 :=
      continuousAt_id.prodMk hw'1.continuousAt
    have hpair_0 : ((0 : ℝ), w' 0) ∈ ball (0 : ℝ × E) r_lp := by simp [hw'0, hr_lp]
    obtain ⟨δ₃, hδ₃, hpair_ball⟩ := Metric.eventually_nhds_iff_ball.mp
      (hcont_pair.eventually (isOpen_ball.mem_nhds hpair_0))
    let δ₀ := min (min δ₁ δ₂) (min δ₃ rw)
    have hδ₀ : 0 < δ₀ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hrw)
    have hw'_G (t : ℝ) (ht : |t| < δ₀) : t • deriv w' t = G (t, w' t) := by
      rcases eq_or_ne t 0 with rfl | ht0
      · rw [zero_smul, hw'0]; exact hG0.symm
      · have ht_rg : |t| < rg :=
          (ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))).trans_le (min_le_left _ _)
        obtain ⟨hg_t, hg₁_pos⟩ := hg_on t ht_rg
        have ht_δ₁ : t ∈ ball (0 : ℝ) δ₁ :=
          mem_ball_zero_iff.mpr (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        have ht_δ₂ : t ∈ ball (0 : ℝ) δ₂ :=
          mem_ball_zero_iff.mpr (ht.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        have hdw' : deriv w' t = deriv u' (y + t) := by
          have hd_w' : HasDerivAt w' (deriv w' t) t :=
            ((hw'_diff t ht_δ₁).differentiableAt one_ne_zero).hasDerivAt
          have hd_lin : HasDerivAt (fun x : ℝ ↦ x - y) 1 (y + t) := by
            simpa using (hasDerivAt_id (y + t)).sub_const y
          have hd_shift : HasDerivAt w' (deriv w' t) ((y + t) - y) := by
            simpa [add_sub_cancel_left] using hd_w'
          have hd_u' : HasDerivAt u' (deriv w' t) (y + t) := by
            have heq_u' : u' = fun x ↦ w' (x - y) + u₀ := by ext x; simp [w']
            rw [heq_u']
            exact ((hd_shift.scomp (y + t) hd_lin).add_const u₀).congr_deriv (one_smul ℝ _)
          exact hd_u'.deriv.symm
        have hode_t := hw'_ode_ball t ht_δ₂
        rw [hg_t, ← hdw', mul_comm t (g₁ (y + t)), mul_smul] at hode_t
        have hinv := congrArg ((g₁ (y + t))⁻¹ • ·) hode_t
        rw [inv_smul_smul₀ hg₁_pos.ne'] at hinv
        simpa [G, shift, w'] using hinv
    have hw'_eq_loc (t₀ : ℝ) (ht₀ : |t₀| < δ₀) : w' t₀ = w_loc t₀ := by
      let γ : ℝ → ℝ × E := fun s ↦ (t₀ * Real.exp s, w' (t₀ * Real.exp s))
      have hts (s : ℝ) (hs : s ∈ Iic (0 : ℝ)) : |t₀ * Real.exp s| < δ₀ := by
        rw [abs_mul, abs_of_pos (Real.exp_pos s)]
        exact (mul_le_of_le_one_right (abs_nonneg t₀) (Real.exp_le_one_iff.mpr hs)).trans_lt ht₀
      have hγ_maps : MapsTo γ (Iic 0) (closedBall 0 r_lp) := fun s hs ↦
        ball_subset_closedBall (hpair_ball (t₀ * Real.exp s) (mem_ball_zero_iff.mpr
          ((hts s hs).trans_le ((min_le_right _ _).trans (min_le_left _ _)))))
      have hγ_ic : IsIntegralCurveOn γ (fun _ w ↦ V w) (Iic 0) := fun s hs ↦ by
        let τ := t₀ * Real.exp s
        have hτ_δ₁ : τ ∈ ball (0 : ℝ) δ₁ :=
          mem_ball_zero_iff.mpr ((hts s hs).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        have hdw' : HasDerivAt w' (deriv w' τ) τ :=
          ((hw'_diff τ hτ_δ₁).differentiableAt one_ne_zero).hasDerivAt
        have hexp_d : HasDerivAt (fun r : ℝ ↦ t₀ * Real.exp r) τ s := by
          simpa [τ, mul_comm] using (Real.hasDerivAt_exp s).const_mul t₀
        have hd_comp : HasDerivAt (fun r ↦ w' (t₀ * Real.exp r)) (G (τ, w' τ)) s := by
          rw [← hw'_G τ (hts s hs)]
          exact hdw'.scomp s hexp_d
        exact (HasDerivAt.prodMk hexp_d hd_comp).hasDerivWithinAt
      have hQ_norm : ‖(ContinuousLinearMap.id ℝ (ℝ × E) - P) (t₀, w' t₀)‖ ≤ ρ := by
        rw [hQ_apply]
        exact (hξ_lt_ρ (ht₀.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).le
      have hmem : (t₀, w' t₀) ∈ {z : ℝ × E |
          (∃ η : ℝ → ℝ × E, IsIntegralCurveOn η (fun _ w ↦ V w) (Iic 0) ∧
            η 0 = z ∧ MapsTo η (Iic 0) (closedBall 0 r_lp)) ∧
          ‖(ContinuousLinearMap.id ℝ (ℝ × E) - P) z‖ ≤ ρ} :=
        ⟨⟨γ, hγ_ic, by simp [γ], hγ_maps⟩, hQ_norm⟩
      rw [hset_eq] at hmem
      obtain ⟨v, ⟨⟨z', rfl⟩, -⟩, hv_eq⟩ := hmem
      exact hw_recover hv_eq
    have hu'_eq_loc : u' =ᶠ[𝓝 y] u_loc := by
      filter_upwards [Metric.ball_mem_nhds y hδ₀] with x hx
      have ht : |x - y| < δ₀ := by simpa [Real.dist_eq] using hx
      have hwx := hw'_eq_loc (x - y) ht
      dsimp only [w'] at hwx
      rw [show y + (x - y) = x by ring] at hwx
      simpa [u_loc, sub_eq_iff_eq_add'] using hwx
    exact hu'_eq_loc.trans hu_nhds_y.symm

/-- **Global smooth existence and `C¹`-germ uniqueness for first-order Hurwitz singular initial
value problems.** -/
theorem exists_unique_smooth_singularFirstOrderIVP {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {g : ℝ → ℝ} {F : ℝ × E → E} {y : ℝ} {u₀ : E}
    (hg : ContDiff ℝ ∞ g) (hF : ContDiff ℝ ∞ F)
    (hgy : g y = 0) (hF0 : F (y, u₀) = 0) (hδ : 0 < deriv g y)
    (hΓ : (fderiv ℝ (fun u ↦ F (y, u)) u₀).IsHurwitzStable) :
    ∃ r > 0, ∃ u : ℝ → E,
      ContDiff ℝ ∞ u ∧
      ContDiffOn ℝ ∞ u (Ioo (y - r) (y + r)) ∧
      u y = u₀ ∧
      (∀ x ∈ Ioo (y - r) (y + r), g x • deriv u x = F (x, u x)) ∧
      (∀ u' : ℝ → E, ContDiffAt ℝ 1 u' y → u' y = u₀ →
        (∀ᶠ x in 𝓝 y, g x • deriv u' x = F (x, u' x)) → u' =ᶠ[𝓝 y] u) := by
  obtain ⟨r, hr, u, -, -, hu_sm, hu_on, huy, hu_ode, hu_uniq⟩ :=
    exists_unique_contDiffOn_singularFirstOrderIVP isOpen_univ (mem_univ y) isOpen_univ
      (mem_univ (y, u₀)) hg.contDiffOn hF.contDiffOn hgy hF0 hδ hΓ
  exact ⟨r, hr, u, hu_sm, hu_on, huy, hu_ode, hu_uniq⟩

/-- **First-derivative identity at the singularity for first-order singular systems.** Any `C²`
solution of `g(x) • u'(x) = F(x, u(x))` near `y` with `g(y) = 0` and `u(y) = u₀` satisfies
`g'(y) • u'(y) - D_u F(y, u₀)(u'(y)) = ∂_x F(y, u₀)`. -/
theorem deriv_singularFirstOrderIVP {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ} {F : ℝ × E → E} {u : ℝ → E} {y : ℝ} {u₀ : E}
    (hg : DifferentiableAt ℝ g y) (hF : DifferentiableAt ℝ F (y, u₀))
    (hu : ContDiffAt ℝ 2 u y) (hgy : g y = 0) (huy : u y = u₀)
    (hode : ∀ᶠ x in 𝓝 y, g x • deriv u x = F (x, u x)) :
    deriv g y • deriv u y - fderiv ℝ (fun v ↦ F (y, v)) u₀ (deriv u y) =
      deriv (fun x ↦ F (x, u₀)) y := by
  have hdu_diff : DifferentiableAt ℝ (deriv u) y :=
    (hu.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hlhs : HasDerivAt (fun x ↦ g x • deriv u x) (deriv g y • deriv u y) y := by
    simpa [hgy] using hg.hasDerivAt.fun_smul hdu_diff.hasDerivAt
  let LF := fderiv ℝ F (y, u₀)
  have hu_d : HasDerivAt u (deriv u y) y := (hu.differentiableAt (by norm_num)).hasDerivAt
  have hF_d : HasFDerivAt F LF (y, u y) := by rw [huy]; exact hF.hasFDerivAt
  have hrhs : HasDerivAt (fun x ↦ F (x, u x)) (LF (1, deriv u y)) y :=
    hF_d.comp_hasDerivAt y (HasDerivAt.prodMk (hasDerivAt_id y) hu_d)
  have heq : deriv g y • deriv u y = LF (1, deriv u y) := by
    rw [← hlhs.deriv, ← hrhs.deriv]; exact Filter.EventuallyEq.deriv_eq hode
  have hFx : deriv (fun x ↦ F (x, u₀)) y = LF (1, 0) :=
    (hF.hasFDerivAt.comp_hasDerivAt y
      (HasDerivAt.prodMk (hasDerivAt_id y) (hasDerivAt_const y u₀))).deriv
  have hFu : fderiv ℝ (fun v ↦ F (y, v)) u₀ = LF.comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    (hF.hasFDerivAt.comp u₀ (hasFDerivAt_prodMk_right y u₀)).fderiv
  rw [heq, hFx, hFu, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← map_sub]
  congr 1; ext <;> simp

end FirstOrderSingularIVP

/-! ### 3. Semi-Linear Second-Order Singular IVPs (Vector and Scalar) -/

section SecondOrderSingularIVP

/-- **Open-neighborhood smooth existence and `C²`-germ uniqueness for vector-valued semi-linear
second-order singular initial value problems.** On a finite-dimensional real normed space `E`,
consider `g(x) • u''(x) = f(x, u(x), u'(x))` with `u(y) = u₀` and `u'(y) = u₁`, where `g` and `f`
are smooth on open neighborhoods of `y` and `(y, u₀, u₁)`, `g(y) = 0`, `f(y, u₀, u₁) = 0`,
`g'(y) > 0`, and `D_w f(y, u₀, u₁)` is Hurwitz stable. Then there exist `r > 0` and a globally
smooth solution `u : ℝ → E` on `(y - r, y + r)` whose germ at `y` is unique among all `C²`
solutions. -/
theorem exists_unique_contDiffOn_vectorSecondOrderIVP {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {g : ℝ → ℝ} {f : ℝ × E × E → E}
    {Ug : Set ℝ} {Uf : Set (ℝ × E × E)} {y : ℝ} {u₀ u₁ : E}
    (hUg : IsOpen Ug) (hy : y ∈ Ug) (hUf : IsOpen Uf) (hyu : (y, u₀, u₁) ∈ Uf)
    (hg : ContDiffOn ℝ ∞ g Ug) (hf : ContDiffOn ℝ ∞ f Uf)
    (hgy : g y = 0) (hf0 : f (y, u₀, u₁) = 0) (hδ : 0 < deriv g y)
    (hΓ₂ : (fderiv ℝ (fun w ↦ f (y, u₀, w)) u₁).IsHurwitzStable) :
    ∃ r > 0, ∃ u : ℝ → E,
      ContDiff ℝ ∞ u ∧
      ContDiffOn ℝ ∞ u (Ioo (y - r) (y + r)) ∧
      u y = u₀ ∧
      deriv u y = u₁ ∧
      (∀ x ∈ Ioo (y - r) (y + r), g x • deriv (deriv u) x = f (x, u x, deriv u x)) ∧
      (∀ u' : ℝ → E, ContDiffAt ℝ 2 u' y → u' y = u₀ → deriv u' y = u₁ →
        (∀ᶠ x in 𝓝 y, g x • deriv (deriv u') x = f (x, u' x, deriv u' x)) → u' =ᶠ[𝓝 y] u) := by
  obtain ⟨g₁, rg₀, hrg₀, hg₁_smooth, hg₁_y, hg_fac⟩ :=
    exists_smooth_hadamard_factor_scalar hg (hUg.mem_nhds hy) hgy
  have hg₁_pos_nhds : ∀ᶠ x in 𝓝 y, 0 < g₁ x :=
    hg₁_smooth.continuous.continuousAt.eventually (lt_mem_nhds (by simpa [hg₁_y] using hδ))
  obtain ⟨rg₁, hrg₁, hg₁_ball⟩ := Metric.eventually_nhds_iff.mp hg₁_pos_nhds
  let rg := min rg₀ rg₁
  have hrg : 0 < rg := lt_min hrg₀ hrg₁
  have hg_on (x : ℝ) (hx : x ∈ Ioo (y - rg) (y + rg)) :
      g x = (x - y) * g₁ x ∧ 0 < g₁ x := by
    have hx₀ : x ∈ Ioo (y - rg₀) (y + rg₀) :=
      ⟨by linarith [hx.1, min_le_left rg₀ rg₁], by linarith [hx.2, min_le_left rg₀ rg₁]⟩
    have hx₁ : dist x y < rg₁ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1, min_le_right rg₀ rg₁], by linarith [hx.2, min_le_right rg₀ rg₁]⟩
    exact ⟨hg_fac x hx₀, hg₁_ball hx₁⟩
  let φ : ℝ × (E × E) → ℝ × E × E := fun p ↦ (p.1, u₀ + (p.1 - y) • p.2.1, p.2.2)
  have hφ_smooth : ContDiff ℝ ∞ φ :=
    contDiff_fst.prodMk
      ((contDiff_const.add ((contDiff_fst.sub contDiff_const).smul
        (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd))
  have hUF_open : IsOpen (φ ⁻¹' Uf) := hUf.preimage hφ_smooth.continuous
  have hy_UF : (y, (u₁, u₁)) ∈ φ ⁻¹' Uf := by simp [φ, hyu]
  let F_sys : ℝ × (E × E) → E × E := fun p ↦ (g₁ p.1 • (p.2.2 - p.2.1), f (φ p))
  have hF_smooth : ContDiffOn ℝ ∞ F_sys (φ ⁻¹' Uf) :=
    ((hg₁_smooth.comp contDiff_fst).smul
      ((contDiff_snd.comp contDiff_snd).sub (contDiff_fst.comp contDiff_snd))).contDiffOn.prodMk
      (hf.comp hφ_smooth.contDiffOn (Subset.refl _))
  have hF0 : F_sys (y, (u₁, u₁)) = 0 := by simp [F_sys, φ, hf0]
  let δ := deriv g y
  let Γ₂ : E →L[ℝ] E := fderiv ℝ (fun w ↦ f (y, u₀, w)) u₁
  let Γ_sys : (E × E) →L[ℝ] (E × E) := ContinuousLinearMap.prod
    ((-δ) • ContinuousLinearMap.fst ℝ E E + δ • ContinuousLinearMap.snd ℝ E E)
    (Γ₂.comp (ContinuousLinearMap.snd ℝ E E))
  have hF_vert : fderiv ℝ (fun v : E × E ↦ F_sys (y, v)) (u₁, u₁) = Γ_sys := by
    have hslice : (fun v : E × E ↦ F_sys (y, v)) =
        fun v : E × E ↦ (δ • (v.2 - v.1), f (y, u₀, v.2)) := by
      ext v <;> simp [F_sys, φ, hg₁_y, δ]
    rw [hslice]
    have hd1 : HasFDerivAt (fun v : E × E ↦ δ • (v.2 - v.1))
        ((-δ) • ContinuousLinearMap.fst ℝ E E + δ • ContinuousLinearMap.snd ℝ E E) (u₁, u₁) := by
      refine (((hasFDerivAt_snd (𝕜 := ℝ)).sub (hasFDerivAt_fst (𝕜 := ℝ))).const_smul
        δ).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
      change δ • (p.2 - p.1) = (-δ) • p.1 + δ • p.2
      rw [smul_sub, neg_smul, sub_eq_add_neg, add_comm]
    have hf_w_diff : HasFDerivAt (fun w ↦ f (y, u₀, w)) Γ₂ u₁ := by
      have hf_diff : DifferentiableAt ℝ f (y, u₀, u₁) :=
        (hf.contDiffAt (hUf.mem_nhds hyu)).differentiableAt (by simp)
      have hargF : HasFDerivAt (fun w : E ↦ (y, u₀, w))
          (ContinuousLinearMap.prod (0 : E →L[ℝ] ℝ)
            (ContinuousLinearMap.prod (0 : E →L[ℝ] E) (ContinuousLinearMap.id ℝ E))) u₁ :=
        (hasFDerivAt_const y u₁).prodMk ((hasFDerivAt_const u₀ u₁).prodMk (hasFDerivAt_id u₁))
      exact (hf_diff.hasFDerivAt.comp u₁ hargF).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by
          change fderiv ℝ f (y, u₀, u₁) (0, 0, w) = Γ₂ w
          exact congrArg (fun L : E →L[ℝ] E ↦ L w)
            (hf_diff.hasFDerivAt.comp u₁ hargF).fderiv.symm)
    have hd2 : HasFDerivAt (fun v : E × E ↦ f (y, u₀, v.2))
        (Γ₂.comp (ContinuousLinearMap.snd ℝ E E)) (u₁, u₁) := by
      simpa [Function.comp_def] using hf_w_diff.comp (u₁, u₁) (hasFDerivAt_snd (𝕜 := ℝ))
    exact (hd1.prodMk hd2).fderiv
  have hΓ_hurw : (fderiv ℝ (fun v : E × E ↦ F_sys (y, v)) (u₁, u₁)).IsHurwitzStable := by
    rw [hF_vert]; exact isHurwitzStable_blockUpperTriangular hδ hΓ₂
  obtain ⟨r₁, hr₁, v, -, -, hv_smooth, -, hvy, hv_ode, hv_uniq⟩ :=
    exists_unique_contDiffOn_singularFirstOrderIVP hUg hy hUF_open hy_UF hg hF_smooth
      hgy hF0 hδ hΓ_hurw
  let r := min r₁ rg
  have hr : 0 < r := lt_min hr₁ hrg
  let u : ℝ → E := fun x ↦ u₀ + (x - y) • (v x).1
  have hu_smooth : ContDiff ℝ ∞ u :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).smul (contDiff_fst.comp hv_smooth))
  have huy : u y = u₀ := by simp [u]
  have hdu_formula (x : ℝ) : deriv u x = (v x).1 + (x - y) • (deriv v x).1 := by
    have hv1_d : HasDerivAt (fun s ↦ (v s).1) (deriv v x).1 x :=
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt x
        ((hv_smooth.differentiable (by simp) x).hasDerivAt)
    have hprod := (((hasDerivAt_id x).sub_const y).fun_smul hv1_d).const_add u₀
    simpa [u, add_comm] using hprod.deriv
  have hdu_eq_v2 (x : ℝ) (hx : x ∈ Ioo (y - r) (y + r)) : deriv u x = (v x).2 := by
    have hx₁ : x ∈ Ioo (y - r₁) (y + r₁) :=
      ⟨by linarith [hx.1, min_le_left r₁ rg], by linarith [hx.2, min_le_left r₁ rg]⟩
    have hx_rg : x ∈ Ioo (y - rg) (y + rg) :=
      ⟨by linarith [hx.1, min_le_right r₁ rg], by linarith [hx.2, min_le_right r₁ rg]⟩
    obtain ⟨hg_x, hg₁_pos⟩ := hg_on x hx_rg
    have hv_eq1 : g x • (deriv v x).1 = g₁ x • ((v x).2 - (v x).1) :=
      congrArg Prod.fst (hv_ode x hx₁)
    rw [hg_x, mul_comm (x - y) (g₁ x), mul_smul] at hv_eq1
    have hcanc : (x - y) • (deriv v x).1 = (v x).2 - (v x).1 := by
      simpa [inv_smul_smul₀ hg₁_pos.ne'] using congrArg ((g₁ x)⁻¹ • ·) hv_eq1
    rw [hdu_formula x, hcanc, add_sub_cancel]
  have hduy : deriv u y = u₁ := by
    rw [hdu_eq_v2 y ⟨by linarith, by linarith⟩, hvy]
  have hu_ode (x : ℝ) (hx : x ∈ Ioo (y - r) (y + r)) :
      g x • deriv (deriv u) x = f (x, u x, deriv u x) := by
    have hx₁ : x ∈ Ioo (y - r₁) (y + r₁) :=
      ⟨by linarith [hx.1, min_le_left r₁ rg], by linarith [hx.2, min_le_left r₁ rg]⟩
    have hdu_nhds : deriv u =ᶠ[𝓝 x] fun s ↦ (v s).2 :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) hdu_eq_v2
    have hddu : deriv (deriv u) x = (deriv v x).2 := by
      rw [hdu_nhds.deriv_eq]
      exact ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt x
        ((hv_smooth.differentiable (by simp) x).hasDerivAt)).deriv
    rw [hddu, hdu_eq_v2 x hx]
    exact congrArg Prod.snd (hv_ode x hx₁)
  refine ⟨r, hr, u, hu_smooth, hu_smooth.contDiffOn, huy, hduy, hu_ode, ?_⟩
  · intro u' hu'2 hu'y hdu'y hu'ode
    obtain ⟨v'₁, hv'₁_c1, hv'₁_y, hu'_fac⟩ := exists_contDiff_one_hadamard_factor_vector hu'2
    rw [hu'y] at hu'_fac
    rw [hdu'y] at hv'₁_y
    let v' : ℝ → E × E := fun x ↦ (v'₁ x, deriv u' x)
    have hv'_c1 : ContDiffAt ℝ 1 v' y :=
      hv'₁_c1.contDiffAt.prodMk (hu'2.derivWithin (m := 1) (by norm_num))
    have hv'_y : v' y = (u₁, u₁) := Prod.ext hv'₁_y hdu'y
    have hu'2_ev : ∀ᶠ x in 𝓝 y, ContDiffAt ℝ 2 u' x := hu'2.eventually (by simp)
    have hdfac_ev : deriv u' =ᶠ[𝓝 y] deriv (fun x ↦ u₀ + (x - y) • v'₁ x) :=
      Filter.EventuallyEq.deriv hu'_fac
    have hv'_ode : ∀ᶠ x in 𝓝 y, g x • deriv v' x = F_sys (x, v' x) := by
      filter_upwards [hu'ode, hu'_fac, hdfac_ev, hu'2_ev, Ioo_mem_nhds (sub_lt_self y hrg)
        (lt_add_of_pos_right y hrg)] with x hx_ode hx_fac hx_dfac hx_c2 hx_rg
      obtain ⟨hg_x, -⟩ := hg_on x hx_rg
      have hv'1_d : HasDerivAt v'₁ (deriv v'₁ x) x :=
        (hv'₁_c1.differentiable one_ne_zero x).hasDerivAt
      have hv'2_d : HasDerivAt (deriv u') (deriv (deriv u') x) x :=
        ((hx_c2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
      have hdv' : deriv v' x = (deriv v'₁ x, deriv (deriv u') x) :=
        (HasDerivAt.prodMk hv'1_d hv'2_d).deriv
      have hprod_d : deriv (fun s ↦ u₀ + (s - y) • v'₁ s) x =
          v'₁ x + (x - y) • deriv v'₁ x := by
        have hd_sm := ((hasDerivAt_id x).sub_const y).fun_smul hv'1_d
        simpa [add_comm] using (hd_sm.const_add u₀).deriv
      rw [hprod_d] at hx_dfac
      have hsub_v : (x - y) • deriv v'₁ x = deriv u' x - v'₁ x :=
        eq_sub_of_add_eq' hx_dfac.symm
      rw [hdv']
      ext
      · simp only [Prod.smul_fst, F_sys, v']
        rw [hg_x, mul_comm (x - y) (g₁ x), mul_smul, hsub_v]
      · simp only [Prod.smul_snd, F_sys, φ, v', ← hx_fac]
        exact hx_ode
    have hv'_eq : v' =ᶠ[𝓝 y] v := hv_uniq v' hv'_c1 hv'_y hv'_ode
    filter_upwards [hu'_fac, hv'_eq] with x hx_fac hx_v
    have hv1_eq : v'₁ x = (v x).1 := congrArg Prod.fst hx_v
    rw [hx_fac, hv1_eq]

/-- **Open-neighborhood smooth existence and `C²`-germ uniqueness for scalar semi-linear
second-order singular initial value problems.** -/
theorem exists_unique_contDiffOn_semilinearSecondOrderIVP {g : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    {Ug : Set ℝ} {Uf : Set (ℝ × ℝ × ℝ)} {y u₀ u₁ : ℝ}
    (hUg : IsOpen Ug) (hy : y ∈ Ug) (hUf : IsOpen Uf) (hyu : (y, u₀, u₁) ∈ Uf)
    (hg : ContDiffOn ℝ ∞ g Ug) (hf : ContDiffOn ℝ ∞ f Uf)
    (hgy : g y = 0) (hf0 : f (y, u₀, u₁) = 0)
    (hδ : deriv g y ≠ 0) (hγ : deriv (fun w ↦ f (y, u₀, w)) u₁ ≠ 0)
    (hopp : deriv g y * deriv (fun w ↦ f (y, u₀, w)) u₁ < 0) :
    ∃ r > 0, ∃ u : ℝ → ℝ,
      ContDiff ℝ ∞ u ∧
      ContDiffOn ℝ ∞ u (Ioo (y - r) (y + r)) ∧
      u y = u₀ ∧
      deriv u y = u₁ ∧
      (∀ x ∈ Ioo (y - r) (y + r), g x * deriv (deriv u) x = f (x, u x, deriv u x)) ∧
      (∀ u' : ℝ → ℝ, ContDiffAt ℝ 2 u' y → u' y = u₀ → deriv u' y = u₁ →
        (∀ᶠ x in 𝓝 y, g x * deriv (deriv u') x = f (x, u' x, deriv u' x)) → u' =ᶠ[𝓝 y] u) := by
  have hpos_case {g' : ℝ → ℝ} {f' : ℝ × ℝ × ℝ → ℝ}
      (hg' : ContDiffOn ℝ ∞ g' Ug) (hf' : ContDiffOn ℝ ∞ f' Uf)
      (hg'y : g' y = 0) (hf'0 : f' (y, u₀, u₁) = 0)
      (hδ' : 0 < deriv g' y) (hγ' : deriv (fun w ↦ f' (y, u₀, w)) u₁ < 0) :
      ∃ r > 0, ∃ u : ℝ → ℝ,
        ContDiff ℝ ∞ u ∧ ContDiffOn ℝ ∞ u (Ioo (y - r) (y + r)) ∧
        u y = u₀ ∧ deriv u y = u₁ ∧
        (∀ x ∈ Ioo (y - r) (y + r), g' x * deriv (deriv u) x = f' (x, u x, deriv u x)) ∧
        (∀ u' : ℝ → ℝ, ContDiffAt ℝ 2 u' y → u' y = u₀ → deriv u' y = u₁ →
          (∀ᶠ x in 𝓝 y, g' x * deriv (deriv u') x = f' (x, u' x, deriv u' x)) →
          u' =ᶠ[𝓝 y] u) := by
    have hΓ₂ : (fderiv ℝ (fun w ↦ f' (y, u₀, w)) u₁).IsHurwitzStable := by
      have hfeq : fderiv ℝ (fun w ↦ f' (y, u₀, w)) u₁ =
          deriv (fun w ↦ f' (y, u₀, w)) u₁ • ContinuousLinearMap.id ℝ ℝ :=
        ContinuousLinearMap.ext_ring (by simp)
      rw [hfeq]
      exact isHurwitzStable_smul_id_of_neg hγ'
    simpa only [smul_eq_mul] using
      exists_unique_contDiffOn_vectorSecondOrderIVP hUg hy hUf hyu hg' hf' hg'y hf'0 hδ' hΓ₂
  rcases lt_or_gt_of_ne hδ with hδ_neg | hδ_pos
  · have hγ_pos : 0 < deriv (fun w ↦ f (y, u₀, w)) u₁ :=
      (lt_or_gt_of_ne hγ).resolve_left fun hγ_neg ↦
        not_lt_of_gt (mul_pos_of_neg_of_neg hδ_neg hγ_neg) hopp
    have hδ_neg' : 0 < deriv (fun x ↦ -g x) y := by
      change 0 < deriv (-g) y; rw [deriv.neg]; linarith
    have hγ_neg' : deriv (fun w ↦ -f (y, u₀, w)) u₁ < 0 := by
      change deriv (-(fun w ↦ f (y, u₀, w))) u₁ < 0; rw [deriv.neg]; linarith
    obtain ⟨r, hr, u, hu_sm, hu_on, huy, hduy, hu_ode, hu_uniq⟩ :=
      hpos_case hg.neg hf.neg (by simp [hgy]) (by simp [hf0]) hδ_neg' hγ_neg'
    refine ⟨r, hr, u, hu_sm, hu_on, huy, hduy, fun x hx ↦ ?_, fun u' hu'2 hu'y hdu'y hu'ode ↦ ?_⟩
    · linarith [hu_ode x hx]
    · refine hu_uniq u' hu'2 hu'y hdu'y ?_
      filter_upwards [hu'ode] with x hx
      linarith
  · have hγ_neg : deriv (fun w ↦ f (y, u₀, w)) u₁ < 0 :=
      (lt_or_gt_of_ne hγ).resolve_right fun hγ_pos ↦
        not_lt_of_gt (mul_pos hδ_pos hγ_pos) hopp
    exact hpos_case hg hf hgy hf0 hδ_pos hγ_neg

/-- **Smooth existence and `C²`-germ uniqueness for semi-linear second-order singular initial value
problems.** For globally smooth `g : ℝ → ℝ` and `f : ℝ × ℝ × ℝ → ℝ` with `g(y) = 0`,
`f(y, u₀, u₁) = 0`, `g'(y) ≠ 0`, `∂_{u'} f(y, u₀, u₁) ≠ 0`, and `g'(y) * ∂_{u'} f(y, u₀, u₁) < 0`,
the singular initial value problem `g(x) * u''(x) = f(x, u(x), u'(x))`, `u(y) = u₀`, `u'(y) = u₁`
possesses a smooth solution whose germ at `y` is unique among all `C²` solutions. -/
theorem exists_unique_smooth_semilinearSecondOrderIVP {g : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    {y u₀ u₁ : ℝ}
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (hgy : g y = 0) (hf0 : f (y, u₀, u₁) = 0)
    (hδ : deriv g y ≠ 0) (hγ : deriv (fun w ↦ f (y, u₀, w)) u₁ ≠ 0)
    (hopp : deriv g y * deriv (fun w ↦ f (y, u₀, w)) u₁ < 0) :
    ∃ r > 0, ∃ u : ℝ → ℝ,
      ContDiff ℝ ∞ u ∧
      ContDiffOn ℝ ∞ u (Ioo (y - r) (y + r)) ∧
      u y = u₀ ∧
      deriv u y = u₁ ∧
      (∀ x ∈ Ioo (y - r) (y + r), g x * deriv (deriv u) x = f (x, u x, deriv u x)) ∧
      (∀ u' : ℝ → ℝ, ContDiffAt ℝ 2 u' y → u' y = u₀ → deriv u' y = u₁ →
        (∀ᶠ x in 𝓝 y, g x * deriv (deriv u') x = f (x, u' x, deriv u' x)) → u' =ᶠ[𝓝 y] u) :=
  exists_unique_contDiffOn_semilinearSecondOrderIVP isOpen_univ (mem_univ y) isOpen_univ
    (mem_univ (y, u₀, u₁)) hg.contDiffOn hf.contDiffOn hgy hf0 hδ hγ hopp

/-- **Alias for the main scalar semi-linear second-order singular existence and uniqueness
theorem.** -/
theorem thm_exunisql2 {g : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {y u₀ u₁ : ℝ}
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (hgy : g y = 0) (hf0 : f (y, u₀, u₁) = 0)
    (hδ : deriv g y ≠ 0) (hγ : deriv (fun w ↦ f (y, u₀, w)) u₁ ≠ 0)
    (hopp : deriv g y * deriv (fun w ↦ f (y, u₀, w)) u₁ < 0) :
    ∃ r > 0, ∃ u : ℝ → ℝ,
      ContDiff ℝ ∞ u ∧
      ContDiffOn ℝ ∞ u (Ioo (y - r) (y + r)) ∧
      u y = u₀ ∧
      deriv u y = u₁ ∧
      (∀ x ∈ Ioo (y - r) (y + r), g x * deriv (deriv u) x = f (x, u x, deriv u x)) ∧
      (∀ u' : ℝ → ℝ, ContDiffAt ℝ 2 u' y → u' y = u₀ → deriv u' y = u₁ →
        (∀ᶠ x in 𝓝 y, g x * deriv (deriv u') x = f (x, u' x, deriv u' x)) → u' =ᶠ[𝓝 y] u) :=
  exists_unique_smooth_semilinearSecondOrderIVP hg hf hgy hf0 hδ hγ hopp

end SecondOrderSingularIVP

end Papers.arxiv_2301_01041
