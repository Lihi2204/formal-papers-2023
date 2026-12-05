/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Bonettini, Peter Ochs, Marco Prato,
   Simone Rebegoldi, "An abstract convergence framework with application to inertial inexact
   forward--backward methods", arXiv:2302.07545 (v1), https://arxiv.org/abs/2302.07545v1, DOI:
   https://doi.org/10.1007/s10589-022-00441-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2302_07545.InexactProximal

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Variational Image Restoration Splittings and Inertial Line-Search Parameters

Nonnegative-orthant variational image restoration splittings and inertial proximal line-search
parameter-selection bounds in Section 5 (`Numerical illustration`) of Silvia Bonettini, Peter
Ochs, Marco Prato, and Simone Rebegoldi, *An abstract convergence framework with application to
inertial inexact forward--backward methods*, Computational Optimization and Applications **84**
(2023), 319--361 (`arXiv:2302.07545v1`), under standard Lean axioms.

## Main declarations
- `nonnegOrthant`, `effectiveDomain_coe_add_charIndicator_nonnegOrthant`,
  `isProperClosedConvex_coe_add_charIndicator_nonnegOrthant`.
- `lorentzianFilterReg`, `l1OrthantTerm`, `isProperClosedConvex_l1OrthantTerm`,
  `isSmoothOnDomainClosure_lorentzianFilterReg`, `hasLipschitzGradOnDomain_lorentzianFilterReg`,
  `isCompositeBoundedBelow_lorentzian_l1Orthant`, `not_convexOn_lorentzianFilterReg`.
- `ipila_stepsize_and_inertia_bounds`, `ipila_merit_le_of_local_descent`.
- `signalDomain`, `signalDepDiscrepancy`, `tvOrthantTerm`, `isProperClosedConvex_tvOrthantTerm`,
  `isSmoothOnDomainClosure_signalDepDiscrepancy`, `hasLipschitzGradOnDomain_signalDepDiscrepancy`,
  `isCompositeBoundedBelow_signalDep_tvOrthant`, `not_convexOn_signalDepDiscrepancy`.

## Source correspondence
Anchored to `Section_numerical.tex` (`arXiv:2302.07545v1`,
lines 1–101):
- `Section_numerical.tex:3–9` (`\eqref{eq:model}`): `nonnegOrthant`, `zero_mem_nonnegOrthant`,
  `convex_nonnegOrthant`, `isClosed_nonnegOrthant`,
  `effectiveDomain_coe_add_charIndicator_nonnegOrthant`,
  `isProperClosedConvex_coe_add_charIndicator_nonnegOrthant`.
- `Section_numerical.tex:10–22`: `lorentzianFilterReg`,
  `l1OrthantTerm`, `effectiveDomain_l1OrthantTerm`, `isProperClosedConvex_l1OrthantTerm`,
  `isSmoothOnDomainClosure_lorentzianFilterReg`, `hasGradientAt_lorentzianFilterReg`,
  `hasLipschitzGradOnDomain_lorentzianFilterReg`, `isCompositeBoundedBelow_lorentzian_l1Orthant`,
  `not_convexOn_lorentzianFilterReg`.
- `Section_numerical.tex:24–39` (`\eqref{eq:Lk_numerical}`): `ipila_stepsize_and_inertia_bounds`,
  `ipila_merit_le_of_local_descent`.
- `Section_numerical.tex:85–97`: `signalDomain`,
  `isOpen_signalDomain`, `nonnegOrthant_subset_signalDomain`, `signalDepDiscrepancy`,
  `tvOrthantTerm`, `effectiveDomain_tvOrthantTerm`, `isProperClosedConvex_tvOrthantTerm`,
  `isSmoothOnDomainClosure_signalDepDiscrepancy`,
  `hasGradientAt_signalDepDiscrepancy_of_mem_signalDomain`,
  `hasLipschitzGradOnDomain_signalDepDiscrepancy`, `isCompositeBoundedBelow_signalDep_tvOrthant`,
  `not_convexOn_signalDepDiscrepancy`.

## Formalization Notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2302_07545
open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace Gradient

/-! ### Nonnegative Orthant and Constrained Convex Nonsmooth Splitting -/
section NonnegOrthant
/-- The nonnegative orthant $\{x \in \mathbb{R}^n : \forall i,\, 0 \le x_i\}$. -/
def nonnegOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin n, 0 ≤ x i}
theorem nonnegOrthant_def (n : ℕ) : nonnegOrthant n = {x | ∀ i : Fin n, 0 ≤ x i} := rfl
@[simp, grind =] theorem mem_nonnegOrthant_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ nonnegOrthant n ↔ ∀ i : Fin n, 0 ≤ x i := Iff.rfl
/-- The origin belongs to `nonnegOrthant n`. -/
theorem zero_mem_nonnegOrthant (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ nonnegOrthant n := fun _ ↦ le_rfl
/-- `nonnegOrthant n` is a convex subset of `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_nonnegOrthant (n : ℕ) : Convex ℝ (nonnegOrthant n) :=
  fun _ hx _ hy _ _ ha hb _ i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
/-- `nonnegOrthant n` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_nonnegOrthant (n : ℕ) : IsClosed (nonnegOrthant n) := by
  have heq : nonnegOrthant n = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x i} := by
    ext x; simp
  rw [heq]; exact isClosed_iInter fun i ↦
    isClosed_le continuous_const (EuclideanSpace.proj i).continuous
/-- Adding `charIndicator (nonnegOrthant n)` to a real function gives domain `nonnegOrthant n`. -/
@[simp] theorem effectiveDomain_coe_add_charIndicator_nonnegOrthant {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    effectiveDomain (fun x ↦ (φ x : EReal) + charIndicator (nonnegOrthant n) x) =
      nonnegOrthant n := by
  ext x; by_cases hx : x ∈ nonnegOrthant n <;> simp [hx, EReal.coe_ne_top]
/-- For continuous convex `φ`, `(φ · : EReal) + charIndicator (nonnegOrthant n)` satisfies
`IsProperClosedConvex`. -/
theorem isProperClosedConvex_coe_add_charIndicator_nonnegOrthant {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cont : Continuous φ)
    (hφ_conv : ConvexOn ℝ Set.univ φ) :
    IsProperClosedConvex (fun x ↦ (φ x : EReal) + charIndicator (nonnegOrthant n) x) := by
  rw [isProperClosedConvex_iff, isProperPotential_iff_effectiveDomain_nonempty,
    effectiveDomain_coe_add_charIndicator_nonnegOrthant]
  refine ⟨⟨fun x ↦ ?_, ⟨0, zero_mem_nonnegOrthant n⟩⟩, fun x ↦ ?_, ?_⟩
  · rw [ne_eq, EReal.add_eq_bot_iff]
    rintro (h1 | h2); exacts [EReal.coe_ne_bot _ h1, charIndicator_ne_bot _ x h2]
  · exact ((continuous_coe_real_ereal.comp hφ_cont).continuousAt.lowerSemicontinuousAt).add'
      ((lowerSemicontinuous_charIndicator_iff.2 (isClosed_nonnegOrthant n)) x)
      (EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _)))
  · classical
    have hite : {p : EuclideanSpace ℝ (Fin n) × ℝ |
        (φ p.1 : EReal) + charIndicator (nonnegOrthant n) p.1 ≤ (p.2 : EReal)} =
          {p | (if p.1 ∈ nonnegOrthant n then (φ p.1 : EReal) else ⊤) ≤ (p.2 : EReal)} := by
      ext p; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]; split_ifs with hp
      · rw [charIndicator_of_mem hp, add_zero]
      · rw [charIndicator_of_notMem hp, EReal.coe_add_top]
    rw [hite]; exact TauCeti.convexOn_iff_convex_epigraph_ite.1
      (hφ_conv.subset (subset_univ _) (convex_nonnegOrthant n))
end NonnegOrthant

/-! ### Separable Euclidean Gradient and Adjoint Lipschitz Helpers -/
section EuclideanSeparableHelpers
private lemma continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι] {f : ι → X → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  suffices ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have h : Continuous (fun x ↦ f a x + ∑ i ∈ t, f i x) := Continuous.add (hf a) ih
    simpa only [Finset.sum_insert ha] using h
private lemma hasGradientAt_sum_comp_clm {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (ψ ψ' : Fin n → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hψ : ∀ i : Fin n, HasDerivAt (ψ i) (ψ' i (A x i)) (A x i)) :
    HasGradientAt (fun z ↦ ∑ i : Fin n, ψ i (A z i))
      (A.adjoint (WithLp.toLp 2 fun i : Fin n ↦ ψ' i (A x i))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  set v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦ ψ' i (A x i)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasFDerivAt (fun z ↦ ψ i (A z i))
      (ψ' i (A x i) • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp A)) x := fun i _ ↦
    HasDerivAt.comp_hasFDerivAt x (hψ i) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp A).hasFDerivAt
  have hsum := (HasFDerivAt.sum hterm).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (Finset.sum_apply z Finset.univ fun i y ↦ ψ i (A y i)).symm)
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  rw [sum_apply, InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
    PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ψ' i (A x i) * A h i = A h i * v i; simp [v, mul_comm]
private lemma norm_adjoint_toLp_sub_le {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (φ : Fin n → ℝ → ℝ) {M : ℝ}
    (hM : 0 ≤ M) {x y : EuclideanSpace ℝ (Fin n)}
    (hlip : ∀ i : Fin n, |φ i (A x i) - φ i (A y i)| ≤ M * |A x i - A y i|) :
    ‖A.adjoint (WithLp.toLp 2 fun i ↦ φ i (A x i)) -
        A.adjoint (WithLp.toLp 2 fun i ↦ φ i (A y i))‖ ≤ M * ‖A‖ ^ 2 * ‖x - y‖ := by
  set vx : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ φ i (A x i)
  set vy : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ φ i (A y i)
  have hsq : ‖vx - vy‖ ^ 2 ≤ (M * ‖A (x - y)‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : ‖(vx - vy) i‖ ≤ M * ‖A (x - y) i‖ := by
      change |φ i (A x i) - φ i (A y i)| ≤ M * |A (x - y) i|; rw [map_sub]; exact hlip i
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hi 2
  have hv_le : ‖vx - vy‖ ≤ M * ‖A (x - y)‖ := by
    nlinarith [norm_nonneg (vx - vy), mul_nonneg hM (norm_nonneg (A (x - y)))]
  have hadj : ‖A.adjoint (vx - vy)‖ ≤ ‖A‖ * ‖vx - vy‖ := by
    have h1 := A.adjoint.le_opNorm (vx - vy); rwa [ContinuousLinearMap.adjoint.norm_map A] at h1
  rw [← map_sub]
  calc ‖A.adjoint (vx - vy)‖ ≤ ‖A‖ * ‖vx - vy‖ := hadj
    _ ≤ ‖A‖ * (M * ‖A (x - y)‖) := mul_le_mul_of_nonneg_left hv_le (norm_nonneg A)
    _ ≤ ‖A‖ * (M * (‖A‖ * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (A.le_opNorm _) hM) (norm_nonneg A)
    _ = M * ‖A‖ ^ 2 * ‖x - y‖ := by ring
private lemma smul_single_zero_mem_nonnegOrthant {n : ℕ} [NeZero n] {c : ℝ} (hc : 0 ≤ c) :
    c • EuclideanSpace.single (0 : Fin n) (1 : ℝ) ∈ nonnegOrthant n := fun i ↦ by
  change 0 ≤ c * (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) i
  have he : (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) i = if i = 0 then 1 else 0 := by simp
  refine mul_nonneg hc ?_; rw [he]; split_ifs <;> norm_num
private lemma sum_smul_single_zero {n : ℕ} [NeZero n] (f : ℝ → ℝ) (hf0 : f 0 = 0) (c : ℝ) :
    (∑ i : Fin n, f ((c • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) i)) = f c := by
  rw [Finset.sum_eq_single (0 : Fin n)]
  · change f (c * (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) 0) = f c; simp
  · intro i _ hi0; change f (c * (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) i) = 0
    simp [hi0, hf0]
  · exact fun h0 ↦ absurd (Finset.mem_univ (0 : Fin n)) h0
end EuclideanSeparableHelpers

/-! ### Impulse-Noise Lorentzian Filter-Bank Restoration -/
section ImpulseNoiseLorentzian
/-- Lorentzian filter-bank regularizer
$f_0(x) = \rho \sum_{\ell=1}^q \theta_\ell \sum_{i=1}^n \log(1 + (K_\ell x)_i^2)$. -/
noncomputable def lorentzianFilterReg {q n : ℕ} (ρ : ℝ) (θ : Fin q → ℝ)
    (K : Fin q → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ρ * ∑ l : Fin q, θ l * ∑ i : Fin n, Real.log (1 + (K l x i) ^ 2)
theorem lorentzianFilterReg_def {q n : ℕ} (ρ : ℝ) (θ : Fin q → ℝ)
    (K : Fin q → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : lorentzianFilterReg ρ θ K x =
      ρ * ∑ l : Fin q, θ l * ∑ i : Fin n, Real.log (1 + (K l x i) ^ 2) := rfl
/-- Nonsmooth $\ell_1$ data-discrepancy plus nonnegative-orthant indicator term. -/
noncomputable def l1OrthantTerm {n : ℕ}
    (H_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (g x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((∑ i : Fin n, |H_op x i - g i| : ℝ) : EReal) + charIndicator (nonnegOrthant n) x
theorem l1OrthantTerm_def {n : ℕ}
    (H_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (g x : EuclideanSpace ℝ (Fin n)) : l1OrthantTerm H_op g x =
      ((∑ i : Fin n, |H_op x i - g i| : ℝ) : EReal) + charIndicator (nonnegOrthant n) x := rfl
/-- The effective domain of `l1OrthantTerm H_op g` equals `nonnegOrthant n`. -/
@[simp] theorem effectiveDomain_l1OrthantTerm {n : ℕ}
    (H_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) :
    effectiveDomain (l1OrthantTerm H_op g) = nonnegOrthant n :=
  effectiveDomain_coe_add_charIndicator_nonnegOrthant _
/-- `l1OrthantTerm H_op g` is proper, lower semicontinuous, and epigraphically convex. -/
theorem isProperClosedConvex_l1OrthantTerm {n : ℕ}
    (H_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) : IsProperClosedConvex (l1OrthantTerm H_op g) := by
  refine isProperClosedConvex_coe_add_charIndicator_nonnegOrthant
    (continuous_sum_univ fun i ↦ (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      H_op.continuous).sub continuous_const).abs) ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlin : H_op (a • x + b • y) i - g i = a * (H_op x i - g i) + b * (H_op y i - g i) := by
    have happ : H_op (a • x + b • y) i = a * H_op x i + b * H_op y i := by
      rw [map_add, map_smul, map_smul]; rfl
    rw [happ]; linear_combination g i * hab
  rw [hlin]; exact (abs_add_le _ _).trans_eq <| by
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
/-- `lorentzianFilterReg ρ θ K` satisfies `IsSmoothOnDomainClosure` on `Set.univ`. -/
theorem isSmoothOnDomainClosure_lorentzianFilterReg {q n : ℕ} (ρ : ℝ) (θ : Fin q → ℝ)
    (K : Fin q → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (H_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) :
    IsSmoothOnDomainClosure (lorentzianFilterReg ρ θ K) (l1OrthantTerm H_op g) Set.univ :=
  ⟨isOpen_univ, subset_univ _, (contDiff_const.mul (ContDiff.sum fun l _ ↦
    contDiff_const.mul (ContDiff.sum fun i _ ↦ ((contDiff_const.add
      ((((EuclideanSpace.proj (𝕜 := ℝ) i).comp (K l)).contDiff).pow 2)).log
        fun x ↦ (by positivity : 0 < 1 + (K l x i) ^ 2).ne')))).contDiffOn⟩
private lemma hasDerivAt_one_add_sq (t : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
  have hp := (hasDerivAt_pow 2 t).const_add (1 : ℝ)
  rwa [(by ring : ((2 : ℕ) : ℝ) * t ^ (2 - 1) = 2 * t)] at hp
private lemma lipschitz_lorentzian_scalar (t s : ℝ) :
    |2 * t / (1 + t ^ 2) - 2 * s / (1 + s ^ 2)| ≤ 2 * |t - s| := by
  let φ : ℝ → ℝ := fun u ↦ 2 * u / (1 + u ^ 2)
  let φ' : ℝ → ℝ := fun u ↦ (2 * (1 + u ^ 2) - 2 * u * (2 * u)) / (1 + u ^ 2) ^ 2
  have hderiv : ∀ u ∈ (Set.univ : Set ℝ), HasDerivWithinAt φ (φ' u) Set.univ u := fun u _ ↦ by
    have hnum : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
    exact (hnum.div (hasDerivAt_one_add_sq u) (by positivity)).hasDerivWithinAt
  have hbound : ∀ u ∈ (Set.univ : Set ℝ), ‖φ' u‖ ≤ 2 := fun u _ ↦ by
    change |(2 * (1 + u ^ 2) - 2 * u * (2 * u)) / (1 + u ^ 2) ^ 2| ≤ 2
    rw [abs_div, abs_of_pos (by positivity : 0 < (1 + u ^ 2) ^ 2),
      div_le_iff₀ (by positivity : 0 < (1 + u ^ 2) ^ 2), abs_le]
    constructor <;> nlinarith [sq_nonneg u]
  simpa [φ, Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (mem_univ s) (mem_univ t)
/-- Explicit gradient formula for `lorentzianFilterReg ρ θ K` at every `x`. -/
theorem hasGradientAt_lorentzianFilterReg {q n : ℕ} (ρ : ℝ) (θ : Fin q → ℝ)
    (K : Fin q → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : HasGradientAt (lorentzianFilterReg ρ θ K)
      (∑ l : Fin q, (ρ * θ l) • (K l).adjoint
        (WithLp.toLp 2 fun i : Fin n ↦ 2 * K l x i / (1 + (K l x i) ^ 2))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hl : ∀ l ∈ (Finset.univ : Finset (Fin q)),
      HasFDerivAt (fun z ↦ ρ * (θ l * ∑ i : Fin n, Real.log (1 + (K l z i) ^ 2)))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          ((ρ * θ l) • (K l).adjoint
            (WithLp.toLp 2 fun i : Fin n ↦ 2 * K l x i / (1 + (K l x i) ^ 2)))) x := fun l _ ↦ by
    have hg := hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_sum_comp_clm (K l)
      (fun _ s ↦ Real.log (1 + s ^ 2)) (fun _ s ↦ 2 * s / (1 + s ^ 2)) x fun i ↦
        (hasDerivAt_one_add_sq (K l x i)).log (by positivity))
    refine (((hg.const_mul (θ l)).const_mul ρ).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_; rw [map_smul, smul_smul]
  have hsum : HasFDerivAt (lorentzianFilterReg ρ θ K) _ x :=
    (HasFDerivAt.sum hl).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      rw [lorentzianFilterReg_def, Finset.mul_sum, Finset.sum_apply])
  exact hsum.congr_fderiv
    (map_sum (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) _ _).symm
/-- For `0 ≤ ρ` and `∀ l, 0 ≤ θ l`, `lorentzianFilterReg ρ θ K` has `(1 + 2 * ρ * ∑ l, θ l *
‖K l‖ ^ 2)`-Lipschitz gradient across the effective domain of `l1OrthantTerm H_op g`. -/
theorem hasLipschitzGradOnDomain_lorentzianFilterReg {q n : ℕ} {ρ : ℝ} {θ : Fin q → ℝ}
    (K : Fin q → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (H_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (hρ : 0 ≤ ρ) (hθ : ∀ l : Fin q, 0 ≤ θ l) :
    HasLipschitzGradOnDomain (lorentzianFilterReg ρ θ K) (l1OrthantTerm H_op g)
      (1 + 2 * ρ * ∑ l : Fin q, θ l * ‖K l‖ ^ 2) := by
  have hsum_nn : 0 ≤ ∑ l : Fin q, θ l * ‖K l‖ ^ 2 :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hθ l) (sq_nonneg _)
  refine ⟨by positivity, fun x _ y _ ↦ ?_⟩
  rw [(hasGradientAt_lorentzianFilterReg ρ θ K x).gradient,
    (hasGradientAt_lorentzianFilterReg ρ θ K y).gradient, ← Finset.sum_sub_distrib]
  set vx := fun l : Fin q ↦ WithLp.toLp 2 fun i : Fin n ↦ 2 * K l x i / (1 + (K l x i) ^ 2)
  set vy := fun l : Fin q ↦ WithLp.toLp 2 fun i : Fin n ↦ 2 * K l y i / (1 + (K l y i) ^ 2)
  calc ‖∑ l : Fin q, ((ρ * θ l) • (K l).adjoint (vx l) - (ρ * θ l) • (K l).adjoint (vy l))‖
      ≤ ∑ l : Fin q, ‖(ρ * θ l) • ((K l).adjoint (vx l) - (K l).adjoint (vy l))‖ := by
        simpa only [smul_sub] using norm_sum_le Finset.univ _
    _ ≤ ∑ l : Fin q, (ρ * θ l) * (2 * ‖K l‖ ^ 2 * ‖x - y‖) := Finset.sum_le_sum fun l _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hρ (hθ l))]
        exact mul_le_mul_of_nonneg_left
          (norm_adjoint_toLp_sub_le (K l) (fun _ s ↦ 2 * s / (1 + s ^ 2)) zero_le_two
            fun i ↦ lipschitz_lorentzian_scalar (K l x i) (K l y i)) (mul_nonneg hρ (hθ l))
    _ = (2 * ρ * ∑ l : Fin q, θ l * ‖K l‖ ^ 2) * ‖x - y‖ := by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (1 + 2 * ρ * ∑ l : Fin q, θ l * ‖K l‖ ^ 2) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
/-- For `0 ≤ ρ` and `∀ l, 0 ≤ θ l`, the Lorentzian-$\ell_1$ objective is bounded below by `0`. -/
theorem isCompositeBoundedBelow_lorentzian_l1Orthant {q n : ℕ} {ρ : ℝ} {θ : Fin q → ℝ}
    (K : Fin q → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (H_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (hρ : 0 ≤ ρ) (hθ : ∀ l : Fin q, 0 ≤ θ l) :
    IsCompositeBoundedBelow (lorentzianFilterReg ρ θ K) (l1OrthantTerm H_op g) := by
  refine ⟨0, fun x ↦ ?_⟩; rw [TauCeti.erealCompositeObj_def, l1OrthantTerm_def]
  by_cases hx : x ∈ nonnegOrthant n
  · rw [charIndicator_of_mem hx, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact add_nonneg (mul_nonneg hρ (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hθ l)
      (Finset.sum_nonneg fun i _ ↦ Real.log_nonneg (by linarith [sq_nonneg (K l x i)]))))
      (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  · rw [charIndicator_of_notMem hx, EReal.coe_add_top, EReal.coe_add_top]; exact le_top
/-- For `0 < ρ` and `n ≥ 1`, `lorentzianFilterReg` is genuinely nonconvex on `nonnegOrthant n`. -/
theorem not_convexOn_lorentzianFilterReg (n : ℕ) [NeZero n] {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ ConvexOn ℝ (nonnegOrthant n)
      (lorentzianFilterReg ρ (fun _ : Fin 1 ↦ (1 : ℝ))
        (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) := by
  intro hconv
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  have hmid := hconv.2 (smul_single_zero_mem_nonnegOrthant (n := n) zero_le_one)
    (smul_single_zero_mem_nonnegOrthant (n := n) (by norm_num : (0 : ℝ) ≤ 3))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • ((1 : ℝ) • e₀) + (1 / 2 : ℝ) • ((3 : ℝ) • e₀) = (2 : ℝ) • e₀ := by
    rw [smul_smul, smul_smul, ← add_smul]; norm_num
  rw [hcomb] at hmid; simp only [smul_eq_mul] at hmid
  have heval : ∀ c : ℝ, lorentzianFilterReg ρ (fun _ : Fin 1 ↦ (1 : ℝ))
      (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (c • e₀) =
        ρ * Real.log (1 + c ^ 2) := fun c ↦ by
    rw [lorentzianFilterReg_def, Fin.sum_univ_one, one_mul]; congr 1
    exact sum_smul_single_zero (n := n) (fun t ↦ Real.log (1 + t ^ 2)) (by simp) c
  rw [heval 2, heval 1, heval 3] at hmid
  have hlog : Real.log 2 + Real.log 10 < 2 * Real.log 5 := by
    have h20 : Real.log 2 + Real.log 10 = Real.log 20 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h25 : 2 * Real.log 5 = Real.log 25 := by
      have hp := Real.log_pow (5 : ℝ) 2; norm_num at hp ⊢; linarith
    rw [h20, h25]; exact Real.log_lt_log (by norm_num) (by norm_num)
  norm_num at hmid; nlinarith
end ImpulseNoiseLorentzian

/-! ### Adaptive Parameter-Selection Bound for Inertial Line Search -/
section ParameterSelection
/-- Positivity, unit-interval inertia bounds, and exact step-size identities for the adaptive
`(b_k, β_k, α_k)` rule with `0 < γ < 1 / 2` and `0 < L_k`. -/
theorem ipila_stepsize_and_inertia_bounds {γ L_k : ℝ}
    (hγ_pos : 0 < γ) (hγ_lt : γ < 1 / 2) (hL : 0 < L_k) :
    let b_k : ℝ := (L_k + 1) / (L_k + 2 * γ)
    let β_k : ℝ := (b_k - 1) / (b_k - 1 / 2)
    let α_k : ℝ := 2 * (1 - β_k) / (L_k + 2 * γ)
    1 < b_k ∧ 0 < β_k ∧ β_k < 1 ∧ 0 < α_k ∧
      β_k / (2 * α_k) = 1 / 2 - γ ∧ 1 / α_k - L_k / 2 - β_k / (2 * α_k) = 1 / 2 := by
  intro b_k β_k α_k
  have hden1 : 0 < L_k + 2 * γ := by linarith
  have hden2 : 0 < L_k + 2 - 2 * γ := by linarith
  have hb_gt : 1 < b_k := by dsimp only [b_k]; rw [one_lt_div hden1]; linarith
  have hb_half : 0 < b_k - 1 / 2 := by linarith
  have hb1 : b_k - 1 = (1 - 2 * γ) / (L_k + 2 * γ) := by
    dsimp only [b_k]; rw [div_sub_one hden1.ne']; ring
  have hb2 : b_k - 1 / 2 = (L_k + 2 - 2 * γ) / (2 * (L_k + 2 * γ)) := by
    dsimp only [b_k]; rw [div_sub_div _ _ hden1.ne' two_ne_zero]; ring
  have hβ_eq : β_k = 2 * (1 - 2 * γ) / (L_k + 2 - 2 * γ) := by
    dsimp only [β_k]
    rw [div_eq_div_iff hb_half.ne' hden2.ne', hb1, hb2, div_mul_eq_mul_div, mul_div_assoc',
      div_eq_div_iff hden1.ne' (mul_ne_zero two_ne_zero hden1.ne')]; ring
  have h1β : 1 - β_k = (L_k + 2 * γ) / (L_k + 2 - 2 * γ) := by
    rw [hβ_eq, one_sub_div hden2.ne']; ring
  have hα_eq : α_k = 2 / (L_k + 2 - 2 * γ) := by
    dsimp only [α_k]; rw [h1β, mul_div_assoc', div_div, mul_div_mul_right _ _ hden1.ne']
  have hβ_pos : 0 < β_k := by rw [hβ_eq]; exact div_pos (by linarith) hden2
  have hβ_lt : β_k < 1 := by rw [hβ_eq, div_lt_one hden2]; linarith
  have hα_pos : 0 < α_k := by rw [hα_eq]; exact div_pos zero_lt_two hden2
  have hratio : β_k / (2 * α_k) = 1 / 2 - γ := by
    have hmul : β_k = (1 / 2 - γ) * (2 * α_k) := by rw [hβ_eq, hα_eq]; ring
    rw [hmul, mul_div_cancel_right₀ _ (mul_pos zero_lt_two hα_pos).ne']
  refine ⟨hb_gt, hβ_pos, hβ_lt, hα_pos, hratio, ?_⟩
  rw [hratio, hα_eq, one_div_div]; ring
/-- Parameter-selection merit bound under the local quadratic upper bound for `0 < γ < 1 / 2` and
`0 < L_k`. -/
theorem ipila_merit_le_of_local_descent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f₀ : H → ℝ} {f₁ : H → EReal} {γ L_k : ℝ} {x y_tilde : H} (s : H)
    (hf₁ : IsProperClosedConvex f₁) (hγ_pos : 0 < γ) (hγ_lt : γ < 1 / 2) (hL : 0 < L_k)
    (hx : x ∈ effectiveDomain f₁) (hy : y_tilde ∈ effectiveDomain f₁)
    (hdesc : f₀ y_tilde ≤ f₀ x + ⟪gradient f₀ x, y_tilde - x⟫ + L_k / 2 * ‖y_tilde - x‖ ^ 2) :
    let b_k : ℝ := (L_k + 1) / (L_k + 2 * γ)
    let β_k : ℝ := (b_k - 1) / (b_k - 1 / 2)
    let α_k : ℝ := 2 * (1 - β_k) / (L_k + 2 * γ)
    (TauCeti.erealCompositeObj f₀ f₁ y_tilde).toReal + 1 / 2 * ‖y_tilde - x‖ ^ 2 ≤
      (TauCeti.erealCompositeObj f₀ f₁ x).toReal + 1 / 2 * ‖x - s‖ ^ 2 +
        ((inertialSubproblem f₀ f₁ α_k β_k x s y_tilde).toReal - γ * ‖x - s‖ ^ 2) +
        1 / (2 * α_k) * ‖y_tilde - x‖ ^ 2 := by
  intro b_k β_k α_k
  obtain ⟨_, hβ_pos, _, hα_pos, hratio, hrel⟩ :=
    ipila_stepsize_and_inertia_bounds hγ_pos hγ_lt hL
  change 0 < β_k at hβ_pos; change 0 < α_k at hα_pos
  change β_k / (2 * α_k) = 1 / 2 - γ at hratio
  change 1 / α_k - L_k / 2 - β_k / (2 * α_k) = 1 / 2 at hrel
  have hcomp_x : (TauCeti.erealCompositeObj f₀ f₁ x).toReal = f₀ x + (f₁ x).toReal := by
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hf₁.ne_bot x) hx, EReal.toReal_coe,
      TauCeti.compositeObj_def]
  have hcomp_y : (TauCeti.erealCompositeObj f₀ f₁ y_tilde).toReal =
      f₀ y_tilde + (f₁ y_tilde).toReal := by
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hf₁.ne_bot y_tilde) hy, EReal.toReal_coe,
      TauCeti.compositeObj_def]
  have hsub := toReal_inertialSubproblem f₀ α_k β_k x s (hf₁.ne_bot y_tilde) hy
  rw [inner_sub_left, real_inner_smul_left] at hsub
  have hyoung : 2 * ⟪x - s, y_tilde - x⟫ ≤ ‖x - s‖ ^ 2 + ‖y_tilde - x‖ ^ 2 := by
    have hnn := sq_nonneg ‖(x - s) - (y_tilde - x)‖; rw [norm_sub_sq_real] at hnn; linarith
  have hterm : β_k / α_k * ⟪x - s, y_tilde - x⟫ ≤
      β_k / (2 * α_k) * ‖x - s‖ ^ 2 + β_k / (2 * α_k) * ‖y_tilde - x‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hyoung (div_pos hβ_pos (mul_pos zero_lt_two hα_pos)).le
    have hlhs : β_k / (2 * α_k) * (2 * ⟪x - s, y_tilde - x⟫) =
        β_k / α_k * ⟪x - s, y_tilde - x⟫ := by field_simp [hα_pos.ne']
    linarith
  have hrel' : 1 / α_k = 2 * (1 / (2 * α_k)) := by field_simp [hα_pos.ne']
  have hquad_id : (L_k / 2 - 1 / (2 * α_k) + β_k / (2 * α_k) + 1 / 2) * ‖y_tilde - x‖ ^ 2 =
      1 / (2 * α_k) * ‖y_tilde - x‖ ^ 2 := by
    rw [(by linarith : L_k / 2 - 1 / (2 * α_k) + β_k / (2 * α_k) + 1 / 2 = 1 / (2 * α_k))]
  have hs_id : (β_k / (2 * α_k) - 1 / 2 + γ) * ‖x - s‖ ^ 2 = 0 := by
    rw [(by linarith : β_k / (2 * α_k) - 1 / 2 + γ = 0), zero_mul]
  change _ ≤ _; rw [hcomp_y, hcomp_x, hsub]; linarith
end ParameterSelection

/-! ### Signal-Dependent Gaussian Noise and Isotropic Total Variation Restoration -/
section SignalDependentTV
/-- Open positivity domain $\{x \in \mathbb{R}^n : \forall i,\, 0 < a_i (H x)_i + c_i\}$. -/
def signalDomain {n : ℕ} (H_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (a c : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, 0 < a i * H_op x i + c i}
theorem signalDomain_def {n : ℕ} (H_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (a c : Fin n → ℝ) : signalDomain H_op a c = {x | ∀ i : Fin n, 0 < a i * H_op x i + c i} := rfl
@[simp, grind =] theorem mem_signalDomain_iff {n : ℕ}
    {H_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {a c : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ signalDomain H_op a c ↔ ∀ i : Fin n, 0 < a i * H_op x i + c i := Iff.rfl
/-- `signalDomain H_op a c` is open in `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_signalDomain {n : ℕ}
    (H_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (a c : Fin n → ℝ) :
    IsOpen (signalDomain H_op a c) := by
  have heq : signalDomain H_op a c =
      ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 < a i * H_op x i + c i} := by ext x; simp
  rw [heq]; exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const
    ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      H_op.continuous)).add continuous_const)
/-- When `a, c > 0` and `H_op` preserves nonnegativity on `nonnegOrthant n`,
`nonnegOrthant n ⊆ signalDomain H_op a c`. -/
theorem nonnegOrthant_subset_signalDomain {n : ℕ}
    {H_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {a c : Fin n → ℝ}
    (ha : ∀ i : Fin n, 0 < a i) (hc : ∀ i : Fin n, 0 < c i)
    (hH : ∀ x ∈ nonnegOrthant n, ∀ i : Fin n, 0 ≤ H_op x i) :
    nonnegOrthant n ⊆ signalDomain H_op a c := fun x hx i ↦
  add_pos_of_nonneg_of_pos (mul_nonneg (ha i).le (hH x hx i)) (hc i)
/-- Signal-dependent Gaussian noise discrepancy functional. -/
noncomputable def signalDepDiscrepancy {n : ℕ}
    (H_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (a c : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 / 2 * ∑ i : Fin n, ((H_op x i - g i) ^ 2 / (a i * H_op x i + c i) +
    Real.log (a i * H_op x i + c i))
theorem signalDepDiscrepancy_def {n : ℕ}
    (H_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (a c : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    signalDepDiscrepancy H_op g a c x = 1 / 2 * ∑ i : Fin n,
      ((H_op x i - g i) ^ 2 / (a i * H_op x i + c i) + Real.log (a i * H_op x i + c i)) := rfl
/-- Isotropic discrete total variation plus nonnegative-orthant indicator term. -/
noncomputable def tvOrthantTerm {n : ℕ} (ρ : ℝ)
    (D : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((ρ * ∑ i : Fin n, ‖D i x‖ : ℝ) : EReal) + charIndicator (nonnegOrthant n) x
theorem tvOrthantTerm_def {n : ℕ} (ρ : ℝ)
    (D : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin n)) : tvOrthantTerm ρ D x =
      ((ρ * ∑ i : Fin n, ‖D i x‖ : ℝ) : EReal) + charIndicator (nonnegOrthant n) x := rfl
/-- The effective domain of `tvOrthantTerm ρ D` equals `nonnegOrthant n`. -/
@[simp] theorem effectiveDomain_tvOrthantTerm {n : ℕ} (ρ : ℝ)
    (D : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    effectiveDomain (tvOrthantTerm ρ D) = nonnegOrthant n :=
  effectiveDomain_coe_add_charIndicator_nonnegOrthant _
/-- For `0 ≤ ρ`, `tvOrthantTerm ρ D` is proper, lower semicontinuous, and convex. -/
theorem isProperClosedConvex_tvOrthantTerm {n : ℕ} {ρ : ℝ}
    (D : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (hρ : 0 ≤ ρ) :
    IsProperClosedConvex (tvOrthantTerm ρ D) := by
  refine isProperClosedConvex_coe_add_charIndicator_nonnegOrthant
    (continuous_const.mul (continuous_sum_univ fun i ↦ (D i).continuous.norm))
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  change ρ * ∑ i : Fin n, ‖D i (a • x + b • y)‖ ≤
    a * (ρ * ∑ i : Fin n, ‖D i x‖) + b * (ρ * ∑ i : Fin n, ‖D i y‖)
  have hsum : ∑ i : Fin n, ‖D i (a • x + b • y)‖ ≤
      a * ∑ i : Fin n, ‖D i x‖ + b * ∑ i : Fin n, ‖D i y‖ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [map_add, map_smul, map_smul]
    exact (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  exact (mul_le_mul_of_nonneg_left hsum hρ).trans_eq (by ring)
/-- `signalDepDiscrepancy H_op g a c` satisfies `IsSmoothOnDomainClosure` on `signalDomain`. -/
theorem isSmoothOnDomainClosure_signalDepDiscrepancy {n : ℕ}
    {H_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (g : EuclideanSpace ℝ (Fin n)) {a c : Fin n → ℝ} (ρ : ℝ)
    (D : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (ha : ∀ i : Fin n, 0 < a i) (hc : ∀ i : Fin n, 0 < c i)
    (hH : ∀ x ∈ nonnegOrthant n, ∀ i : Fin n, 0 ≤ H_op x i) :
    IsSmoothOnDomainClosure (signalDepDiscrepancy H_op g a c) (tvOrthantTerm ρ D)
      (signalDomain H_op a c) := by
  rw [isSmoothOnDomainClosure_iff, effectiveDomain_tvOrthantTerm,
    (isClosed_nonnegOrthant n).closure_eq]
  refine ⟨isOpen_signalDomain H_op a c, nonnegOrthant_subset_signalDomain ha hc hH,
    contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦ ?_)⟩
  have hu : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ H_op x i)
      (signalDomain H_op a c) := ((EuclideanSpace.proj (𝕜 := ℝ) i).comp H_op).contDiff.contDiffOn
  have hv : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ a i * H_op x i + c i)
      (signalDomain H_op a c) := (contDiffOn_const.mul hu).add contDiffOn_const
  have hne : ∀ x ∈ signalDomain H_op a c, a i * H_op x i + c i ≠ 0 := fun x hx ↦ (hx i).ne'
  exact (((hu.sub contDiffOn_const).pow 2).div hv hne).add (hv.log hne)
private lemma hasDerivAt_mul_add_const (a c u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * t + c) a u := by
  have hm : HasDerivAt (fun t : ℝ ↦ a * t) a u := by simpa using (hasDerivAt_id' u).const_mul a
  exact hm.add_const c
private lemma hasDerivAt_signal_scalar {a c g u : ℝ} (ha : 0 < a) (hv : a * u + c ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (t - g) ^ 2 / (a * t + c) + Real.log (a * t + c))
      (1 / a - (a * g + c) ^ 2 / (a * (a * u + c) ^ 2) + a / (a * u + c)) u := by
  have hnum : HasDerivAt (fun t : ℝ ↦ (t - g) ^ 2) (2 * (u - g)) u := by
    have hp := ((hasDerivAt_id' u).sub_const g).pow 2
    rwa [(by ring : ((2 : ℕ) : ℝ) * (u - g) ^ (2 - 1) * 1 = 2 * (u - g))] at hp
  have hden := hasDerivAt_mul_add_const a c u
  have hsum : HasDerivAt (fun t : ℝ ↦ (t - g) ^ 2 / (a * t + c) + Real.log (a * t + c))
      ((2 * (u - g) * (a * u + c) - (u - g) ^ 2 * a) / (a * u + c) ^ 2 + a / (a * u + c)) u :=
    HasDerivAt.add (hnum.div hden hv) (hden.log hv)
  have halg : (2 * (u - g) * (a * u + c) - (u - g) ^ 2 * a) / (a * u + c) ^ 2 =
      1 / a - (a * g + c) ^ 2 / (a * (a * u + c) ^ 2) := by
    have hv2 : (a * u + c) ^ 2 ≠ 0 := pow_ne_zero 2 hv
    have hav2 : a * (a * u + c) ^ 2 ≠ 0 := mul_ne_zero ha.ne' hv2
    rw [div_sub_div 1 ((a * g + c) ^ 2) ha.ne' hav2, div_eq_div_iff hv2 (mul_ne_zero ha.ne' hav2)]
    ring
  rwa [halg] at hsum
private lemma lipschitz_signal_scalar_nonneg {a c g u w : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hu : 0 ≤ u) (hw : 0 ≤ w) :
    |(1 / a - (a * g + c) ^ 2 / (a * (a * u + c) ^ 2) + a / (a * u + c)) -
        (1 / a - (a * g + c) ^ 2 / (a * (a * w + c) ^ 2) + a / (a * w + c))| ≤
      (2 * (a * g + c) ^ 2 / c ^ 3 + a ^ 2 / c ^ 2) * |u - w| := by
  let φ : ℝ → ℝ := fun t ↦ 1 / a - (a * g + c) ^ 2 / (a * (a * t + c) ^ 2) + a / (a * t + c)
  let φ' : ℝ → ℝ := fun t ↦ 2 * (a * g + c) ^ 2 / (a * t + c) ^ 3 - a ^ 2 / (a * t + c) ^ 2
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (φ' t) (Ici (0 : ℝ)) t := fun t ht ↦ by
    have hvt : 0 < a * t + c := add_pos_of_nonneg_of_pos (mul_nonneg ha.le ht) hc
    have hlin := hasDerivAt_mul_add_const a c t
    have hden2 : HasDerivAt (fun r : ℝ ↦ a * (a * r + c) ^ 2) (2 * a ^ 2 * (a * t + c)) t := by
      have hp := (hlin.pow 2).const_mul a
      rwa [(by ring : a * (((2 : ℕ) : ℝ) * (a * t + c) ^ (2 - 1) * a) =
        2 * a ^ 2 * (a * t + c))] at hp
    have ht1 :=
      ((hasDerivAt_const t ((a * g + c) ^ 2)).div hden2 (by positivity)).const_sub (1 / a)
    have hsum : HasDerivAt φ
        (-((0 * (a * (a * t + c) ^ 2) - (a * g + c) ^ 2 * (2 * a ^ 2 * (a * t + c))) /
          (a * (a * t + c) ^ 2) ^ 2) + (0 * (a * t + c) - a * a) / (a * t + c) ^ 2) t :=
      HasDerivAt.add ht1 ((hasDerivAt_const t a).div hlin hvt.ne')
    have halg : -((0 * (a * (a * t + c) ^ 2) - (a * g + c) ^ 2 * (2 * a ^ 2 * (a * t + c))) /
        (a * (a * t + c) ^ 2) ^ 2) = 2 * (a * g + c) ^ 2 / (a * t + c) ^ 3 := by
      rw [← neg_div, div_eq_div_iff (by positivity) (by positivity)]; ring
    have halg2 : (0 * (a * t + c) - a * a) / (a * t + c) ^ 2 = -(a ^ 2 / (a * t + c) ^ 2) := by
      ring
    rw [halg, halg2, ← sub_eq_add_neg] at hsum; exact hsum.hasDerivWithinAt
  have hbound : ∀ t ∈ Ici (0 : ℝ), ‖φ' t‖ ≤ 2 * (a * g + c) ^ 2 / c ^ 3 + a ^ 2 / c ^ 2 :=
    fun t ht ↦ by
      have hvt_ge : c ≤ a * t + c := le_add_of_nonneg_left (mul_nonneg ha.le ht)
      have hvt_pos : 0 < a * t + c := hc.trans_le hvt_ge
      have hb1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * (a * g + c) ^ 2)
        (by positivity) (pow_le_pow_left₀ hc.le hvt_ge 3)
      have hb2 := div_le_div_of_nonneg_left (sq_nonneg a) (by positivity)
        (pow_le_pow_left₀ hc.le hvt_ge 2)
      change |2 * (a * g + c) ^ 2 / (a * t + c) ^ 3 - a ^ 2 / (a * t + c) ^ 2| ≤ _; rw [abs_le]
      have hnn1 : 0 ≤ 2 * (a * g + c) ^ 2 / (a * t + c) ^ 3 := by positivity
      have hnn2 : 0 ≤ a ^ 2 / (a * t + c) ^ 2 := by positivity
      constructor <;> linarith
  simpa [φ, Real.norm_eq_abs] using
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hw hu
/-- Explicit gradient formula for `signalDepDiscrepancy H_op g a c` on `signalDomain H_op a c`. -/
theorem hasGradientAt_signalDepDiscrepancy_of_mem_signalDomain {n : ℕ}
    {H_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (g : EuclideanSpace ℝ (Fin n)) {a c : Fin n → ℝ} (ha : ∀ i : Fin n, 0 < a i)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ signalDomain H_op a c) :
    HasGradientAt (signalDepDiscrepancy H_op g a c)
      ((1 / 2 : ℝ) • H_op.adjoint (WithLp.toLp 2 fun i : Fin n ↦
        1 / a i - (a i * g i + c i) ^ 2 / (a i * (a i * H_op x i + c i) ^ 2) +
          a i / (a i * H_op x i + c i))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hg := hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_sum_comp_clm H_op
    (fun i t ↦ (t - g i) ^ 2 / (a i * t + c i) + Real.log (a i * t + c i))
    (fun i t ↦ 1 / a i - (a i * g i + c i) ^ 2 / (a i * (a i * t + c i) ^ 2) +
      a i / (a i * t + c i)) x fun i ↦ hasDerivAt_signal_scalar (ha i) (hx i).ne')
  refine ((hg.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_; rw [map_smul]
/-- When `a, c > 0` and `H_op` preserves nonnegativity on `nonnegOrthant n`, there exists `L > 0`
such that `signalDepDiscrepancy H_op g a c` satisfies `HasLipschitzGradOnDomain` relative to
`tvOrthantTerm ρ D`. -/
theorem hasLipschitzGradOnDomain_signalDepDiscrepancy {n : ℕ}
    {H_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (g : EuclideanSpace ℝ (Fin n)) {a c : Fin n → ℝ} (ρ : ℝ)
    (D : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (ha : ∀ i : Fin n, 0 < a i) (hc : ∀ i : Fin n, 0 < c i)
    (hH : ∀ x ∈ nonnegOrthant n, ∀ i : Fin n, 0 ≤ H_op x i) :
    ∃ L : ℝ,
      HasLipschitzGradOnDomain (signalDepDiscrepancy H_op g a c) (tvOrthantTerm ρ D) L := by
  set M_coord : Fin n → ℝ := fun i ↦ 2 * (a i * g i + c i) ^ 2 / (c i) ^ 3 + (a i) ^ 2 / (c i) ^ 2
  set M : ℝ := ∑ i : Fin n, M_coord i
  have hM_coord_nn : ∀ i : Fin n, 0 ≤ M_coord i := fun i ↦ by
    dsimp only [M_coord]; have hci := hc i; positivity
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ hM_coord_nn i
  refine ⟨1 + 1 / 2 * (M * ‖H_op‖ ^ 2), by positivity, fun x hx y hy ↦ ?_⟩
  rw [effectiveDomain_tvOrthantTerm] at hx hy
  have hx_dom := nonnegOrthant_subset_signalDomain ha hc hH hx
  have hy_dom := nonnegOrthant_subset_signalDomain ha hc hH hy
  rw [(hasGradientAt_signalDepDiscrepancy_of_mem_signalDomain g ha hx_dom).gradient,
    (hasGradientAt_signalDepDiscrepancy_of_mem_signalDomain g ha hy_dom).gradient,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hadj := norm_adjoint_toLp_sub_le H_op
    (fun i t ↦ 1 / a i - (a i * g i + c i) ^ 2 / (a i * (a i * t + c i) ^ 2) +
      a i / (a i * t + c i)) hM_nn (x := x) (y := y) fun i ↦
    (lipschitz_signal_scalar_nonneg (g := g i) (ha i) (hc i) (hH x hx i) (hH y hy i)).trans
      (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ ↦ hM_coord_nn j) (Finset.mem_univ i)) (abs_nonneg _))
  calc (1 / 2 : ℝ) * _ ≤ (1 / 2 : ℝ) * (M * ‖H_op‖ ^ 2 * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hadj (by norm_num)
    _ ≤ (1 + 1 / 2 * (M * ‖H_op‖ ^ 2)) * ‖x - y‖ := by have hnn := norm_nonneg (x - y); linarith
/-- When `0 ≤ ρ`, `a, c > 0`, and `H_op` preserves nonnegativity on `nonnegOrthant n`, the
composite signal-dependent Gaussian noise plus TV objective is bounded below. -/
theorem isCompositeBoundedBelow_signalDep_tvOrthant {n : ℕ}
    {H_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (g : EuclideanSpace ℝ (Fin n)) {a c : Fin n → ℝ} {ρ : ℝ}
    (D : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hρ : 0 ≤ ρ) (ha : ∀ i : Fin n, 0 < a i) (hc : ∀ i : Fin n, 0 < c i)
    (hH : ∀ x ∈ nonnegOrthant n, ∀ i : Fin n, 0 ≤ H_op x i) :
    IsCompositeBoundedBelow (signalDepDiscrepancy H_op g a c) (tvOrthantTerm ρ D) := by
  refine ⟨1 / 2 * ∑ i : Fin n, Real.log (c i), fun x ↦ ?_⟩
  rw [TauCeti.erealCompositeObj_def, tvOrthantTerm_def]
  by_cases hx : x ∈ nonnegOrthant n
  · rw [charIndicator_of_mem hx, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff,
      signalDepDiscrepancy_def]
    have hdisc : ∑ i : Fin n, Real.log (c i) ≤ ∑ i : Fin n,
        ((H_op x i - g i) ^ 2 / (a i * H_op x i + c i) + Real.log (a i * H_op x i + c i)) :=
      Finset.sum_le_sum fun i _ ↦ by
        have hci := hc i
        have hv_ge : c i ≤ a i * H_op x i + c i :=
          le_add_of_nonneg_left (mul_nonneg (ha i).le (hH x hx i))
        have hv_pos : 0 < a i * H_op x i + c i := hci.trans_le hv_ge
        have hsq_nn := div_nonneg (sq_nonneg (H_op x i - g i)) hv_pos.le
        have hlog_le := Real.log_le_log hci hv_ge
        linarith
    have htv_nn : 0 ≤ ρ * ∑ i : Fin n, ‖D i x‖ :=
      mul_nonneg hρ (Finset.sum_nonneg fun i _ ↦ norm_nonneg (D i x))
    linarith
  · rw [charIndicator_of_notMem hx, EReal.coe_add_top, EReal.coe_add_top]; exact le_top
/-- `signalDepDiscrepancy` is genuinely nonconvex on `nonnegOrthant n` whenever `n ≥ 1`. -/
theorem not_convexOn_signalDepDiscrepancy (n : ℕ) [NeZero n] :
    ¬ ConvexOn ℝ (nonnegOrthant n)
      (signalDepDiscrepancy (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0
        (fun _ : Fin n ↦ (4 : ℝ)) (fun _ : Fin n ↦ (1 : ℝ))) := by
  intro hconv
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  have hmid := hconv.2 (smul_single_zero_mem_nonnegOrthant (n := n) le_rfl)
    (smul_single_zero_mem_nonnegOrthant (n := n) zero_le_two)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • ((0 : ℝ) • e₀) + (1 / 2 : ℝ) • ((2 : ℝ) • e₀) = (1 : ℝ) • e₀ := by
    rw [smul_smul, smul_smul, ← add_smul]; norm_num
  rw [hcomb] at hmid; simp only [smul_eq_mul] at hmid
  have heval : ∀ t : ℝ, signalDepDiscrepancy
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0
      (fun _ : Fin n ↦ (4 : ℝ)) (fun _ : Fin n ↦ (1 : ℝ)) (t • e₀) =
        1 / 2 * (t ^ 2 / (4 * t + 1) + Real.log (4 * t + 1)) := fun t ↦ by
    rw [signalDepDiscrepancy_def]; congr 1
    simpa only [ContinuousLinearMap.id_apply, PiLp.zero_apply, sub_zero] using
      sum_smul_single_zero (n := n) (fun s ↦ s ^ 2 / (4 * s + 1) + Real.log (4 * s + 1))
        (by simp) t
  rw [heval 1, heval 0, heval 2] at hmid
  have hlog9 : Real.log 9 = 2 * Real.log 3 := by
    have hp := Real.log_pow (3 : ℝ) 2; norm_num at hp ⊢; linarith
  have hexp : Real.exp (2 / 5 : ℝ) ≤ 5 / 3 := by
    have hle := Real.add_one_le_exp (-(2 / 5 : ℝ))
    have hpos := Real.exp_pos (2 / 5 : ℝ); rw [Real.exp_neg] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul; linarith
  have hlog53 : (2 / 5 : ℝ) ≤ Real.log 5 - Real.log 3 := by
    have hl := Real.log_le_log (Real.exp_pos (2 / 5 : ℝ)) hexp
    rwa [Real.log_exp, Real.log_div (by norm_num) (by norm_num)] at hl
  norm_num [hlog9] at hmid; linarith
end SignalDependentTV
end Papers.arxiv_2302_07545
