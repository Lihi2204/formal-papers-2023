module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pritpal Matharu, Bartosz Protas,
   "Adjoint-Based Enforcement of State Constraints in PDE Optimization Problems",
   arXiv:2312.01929 (v2), https://arxiv.org/abs/2312.01929v2, DOI:
   https://doi.org/10.1016/j.jcp.2024.113298. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01929.WeightedSobolev
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Second-Order Elliptic Helmholtz Riesz Boundary-Value Problems on $(0, T)$

This module builds on `Papers.arxiv-2312.01929.WeightedSobolev` to formalize the second-order
elliptic Helmholtz Riesz boundary-value problems on $(0, T)$ used to extract $H^1(0, T; \ell)$
Sobolev gradients and tangent-space normal vectors (`arXiv:2312.01929v2`, Sections 2.1, 3.1,
and 3.2) under standard Lean axioms:

1. Specialized weighted Sobolev spaces `WeightedH1 T ℓ` and the closed zero-endpoint subspace
   `WeightedH10 T ℓ` with continuous representative map `weightedH1ContinuousRepCLM` and vanishing
   endpoint trace characterization.
2. Weak Dirichlet and Neumann Helmholtz Riesz representers (`helmholtzDirichletRiesz`,
   `helmholtzNeumannRiesz`), variational Riesz identities, uniqueness, and endpoint preservation.
3. Classical $C^2([0, T])$ Dirichlet and Neumann Helmholtz boundary-value problems
   (`SolvesHelmholtzDirichletBVP`, `SolvesHelmholtzNeumannBVP`), integration by parts, uniqueness,
   explicit hyperbolic Green's / variation-of-parameters existence (`helmholtzDirichletGreenSol`),
   and weak-classical equivalence (`ofContDiffOnWeightedHp_eq_helmholtzDirichletRiesz`).
4. Fourier sine eigenmodes (`fourierSineMode`) and low-pass spectral filter gain
   (`helmholtzFilterGain`), establishing strict damping of high-frequency gradient oscillations.

## Main declarations

* `WeightedH1`, `WeightedH10`, `weightedH1ContinuousRepCLM`,
  `mem_weightedH10_iff_intervalTraceL_eq_zero`: weighted $H^1(0, T; \ell)$ and $H^1_0(0, T; \ell)$.
* `helmholtzDirichletRiesz`, `helmholtzNeumannRiesz`, `helmholtzDirichletRiesz_eq_dJr`,
  `helmholtzDirichletRiesz_unique`, `helmholtzNeumannRiesz_unique`: weak Sobolev Riesz representers.
* `SolvesHelmholtzDirichletBVP`, `SolvesHelmholtzNeumannBVP`, `helmholtzDirichlet_ibp`,
  `helmholtzNeumann_ibp`, `SolvesHelmholtzDirichletBVP.unique`,
  `SolvesHelmholtzNeumannBVP.unique`, `helmholtzDirichletGreenSol`,
  `helmholtzDirichletGreenSol_solves`, `ofContDiffOnWeightedHp_eq_helmholtzDirichletRiesz`:
  classical existence, uniqueness, and weak-classical equivalence.
* `fourierSineMode`, `helmholtzFilterGain`, `helmholtzFilterGain_strictAnti_mode`,
  `solvesHelmholtzDirichletBVP_fourierSineMode`: low-pass spectral filtering properties.

## Source correspondence

* `mp23a_v14x.tex` (`arXiv:2312.01929v2`):
  Section 2.1, Section 3.1, and Section 3.2.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_01929

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Matrix Topology

/-! ### Section 1: 1D Integration-by-Parts and Primitive Calculus Helpers -/

section CalculusHelpers

private theorem ibp_iteratedDerivWithin {a b : ℝ} (hab : a < b) {j k : ℕ} {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ (j + 1 : ℕ) u (Icc a b))
    (hv : ContDiffOn ℝ (k + 1 : ℕ) v (Icc a b)) :
    ∫ t in a..b,
        iteratedDerivWithin (j + 1) u (Icc a b) t * iteratedDerivWithin k v (Icc a b) t =
      iteratedDerivWithin j u (Icc a b) b * iteratedDerivWithin k v (Icc a b) b -
        iteratedDerivWithin j u (Icc a b) a * iteratedDerivWithin k v (Icc a b) a -
        ∫ t in a..b,
          iteratedDerivWithin j u (Icc a b) t * iteratedDerivWithin (k + 1) v (Icc a b) t := by
  have hs : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hu_diff : ∀ t ∈ uIcc a b, HasDerivWithinAt (iteratedDerivWithin j u (Icc a b))
      (iteratedDerivWithin (j + 1) u (Icc a b) t) (uIcc a b) t := fun t ht ↦ by
    rw [uIcc_of_le hab.le] at ht ⊢; rw [iteratedDerivWithin_succ]
    exact (hu.differentiableOn_iteratedDerivWithin
      (by exact_mod_cast Nat.lt_succ_self j) hs t ht).hasDerivWithinAt
  have hv_diff : ∀ t ∈ uIcc a b, HasDerivWithinAt (iteratedDerivWithin k v (Icc a b))
      (iteratedDerivWithin (k + 1) v (Icc a b) t) (uIcc a b) t := fun t ht ↦ by
    rw [uIcc_of_le hab.le] at ht ⊢; rw [iteratedDerivWithin_succ]
    exact (hv.differentiableOn_iteratedDerivWithin
      (by exact_mod_cast Nat.lt_succ_self k) hs t ht).hasDerivWithinAt
  have hu_int : IntervalIntegrable (iteratedDerivWithin (j + 1) u (Icc a b)) volume a b :=
    (hu.continuousOn_iteratedDerivWithin le_rfl hs).intervalIntegrable_of_Icc hab.le
  have hv_int : IntervalIntegrable (iteratedDerivWithin (k + 1) v (Icc a b)) volume a b :=
    (hv.continuousOn_iteratedDerivWithin le_rfl hs).intervalIntegrable_of_Icc hab.le
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    hv_diff hu_diff hv_int hu_int
  have h1 : (∫ t in a..b,
      iteratedDerivWithin (j + 1) u (Icc a b) t * iteratedDerivWithin k v (Icc a b) t) =
      ∫ t in a..b,
        iteratedDerivWithin k v (Icc a b) t * iteratedDerivWithin (j + 1) u (Icc a b) t :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have h2 : (∫ t in a..b,
      iteratedDerivWithin (k + 1) v (Icc a b) t * iteratedDerivWithin j u (Icc a b) t) =
      ∫ t in a..b,
        iteratedDerivWithin j u (Icc a b) t * iteratedDerivWithin (k + 1) v (Icc a b) t :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [h1, h, h2]; ring

private theorem eqOn_Icc_of_integral_sq_eq_zero {a b : ℝ} (hab : a < b) {d : ℝ → ℝ}
    (hd : ContinuousOn d (Icc a b)) (hint : ∫ t in a..b, d t ^ 2 = 0) :
    ∀ t ∈ Icc a b, d t = 0 := by
  intro t₀ ht₀; by_contra hne
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
    continuousOn_const (hd.pow 2) (fun _ _ ↦ sq_nonneg _) ⟨t₀, ht₀, sq_pos_of_ne_zero hne⟩
  simp only [intervalIntegral.integral_zero, Pi.pow_apply] at hlt; linarith

private theorem hasDerivAt_primitive_zero {h : ℝ → ℝ} (hh : Continuous h) (x : ℝ) :
    HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..y, h s) (h x) x :=
  intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable 0 x)
    (hh.stronglyMeasurableAtFilter volume (𝓝 x)) hh.continuousAt

private theorem contDiff_primitive_zero {n : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ n h) :
    ContDiff ℝ (n + 1 : ℕ) (fun y ↦ ∫ s in (0 : ℝ)..y, h s) := by
  have hcont : Continuous h := hh.continuous
  have hderiv : deriv (fun y ↦ ∫ s in (0 : ℝ)..y, h s) = h :=
    funext fun x ↦ (hasDerivAt_primitive_zero hcont x).deriv
  rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by push_cast; rfl, contDiff_succ_iff_deriv]
  exact ⟨fun x ↦ (hasDerivAt_primitive_zero hcont x).differentiableAt, by simp,
    by simpa [hderiv] using hh⟩

private theorem hasDerivAt_sin_mul (w t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (w * s)) (w * Real.cos (w * t)) t := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sin (w * t)).comp t ((hasDerivAt_id t).const_mul w)

private theorem hasDerivAt_cos_mul (w t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (w * s)) (-(w * Real.sin (w * t))) t := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_cos (w * t)).comp t ((hasDerivAt_id t).const_mul w)

end CalculusHelpers

/-! ### Section 2: Second-Order Elliptic Helmholtz Riesz BVP on $(0, T)$ -/

section HelmholtzBVP

/-- Positive length-scale `Fact` instance for `![1, ℓ]` from `[Fact (0 < ℓ)]`. -/
scoped instance instFactPosScalesH1 {ℓ : ℝ} [hℓ : Fact (0 < ℓ)] :
    Fact (∀ q : Fin (1 + 1), 0 < (![1, ℓ] : Fin (1 + 1) → ℝ) q) :=
  ⟨Fin.forall_fin_two.2 ⟨zero_lt_one, hℓ.out⟩⟩

/-- Specialized length-scale weighted Sobolev space $H^1(0, T; \ell) := H^1(0, T; (1, \ell))$. -/
abbrev WeightedH1 (T ℓ : ℝ) : Type := WeightedHp 0 T 1 ![1, ℓ]

/-- Explicit inner product formula on `WeightedH1 T ℓ`:
$\langle u, v \rangle_{H^1(0, T; \ell)} = \langle u, v \rangle_{L^2(0, T)} +
\ell^2 \langle u', v' \rangle_{L^2(0, T)}$. -/
theorem WeightedH1.inner_eq {T ℓ : ℝ} (u v : WeightedH1 T ℓ) :
    ⟪u, v⟫_ℝ =
      ⟪wkpScalarDerivL 0 T 1 0 u.toWkp, wkpScalarDerivL 0 T 1 0 v.toWkp⟫_ℝ +
        ℓ ^ 2 * ⟪wkpScalarDerivL 0 T 1 1 u.toWkp, wkpScalarDerivL 0 T 1 1 v.toWkp⟫_ℝ := by
  rw [WeightedHp.inner_eq, Fin.sum_univ_two]; simp

/-- Continuous linear map extracting the unique continuous representative on $[0, T]$ of an
element of `WeightedH1 T ℓ` ($T > 0$, $\ell > 0$). -/
def weightedH1ContinuousRepCLM {T : ℝ} (hT : 0 < T) (ℓ : ℝ) [Fact (0 < ℓ)] :
    WeightedH1 T ℓ →L[ℝ] C(Icc 0 T, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL (p := 2) hT).comp
    (weightedHpToWkpCLE 0 T 1 ![1, ℓ]).toContinuousLinearMap

/-- Closed zero-endpoint Sobolev subspace $H^1_0(0, T; \ell) \subseteq H^1(0, T; \ell)$
corresponding to `TauCeti.w1p0Submodule`. -/
def WeightedH10 (T ℓ : ℝ) : Submodule ℝ (WeightedH1 T ℓ) where
  carrier := {u | (u.toWkp : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) ∈
    TauCeti.w1p0Submodule volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2}
  zero_mem' := by
    change ((0 : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2)) ∈
      TauCeti.w1p0Submodule volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2
    exact zero_mem _
  add_mem' {u v} hu hv := by
    change ((u.toWkp : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) +
        (v.toWkp : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2)) ∈
      TauCeti.w1p0Submodule volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2
    exact add_mem hu hv
  smul_mem' c {u} hu := by
    change (c • (u.toWkp : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2)) ∈
      TauCeti.w1p0Submodule volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2
    exact Submodule.smul_mem (TauCeti.w1p0Submodule volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2).toSubmodule
      c hu

@[simp, grind =]
theorem mem_weightedH10_iff {T ℓ : ℝ} (u : WeightedH1 T ℓ) :
    u ∈ WeightedH10 T ℓ ↔
      (u.toWkp : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) ∈
        TauCeti.w1p0Submodule volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2 :=
  Iff.rfl

/-- Characterization of `WeightedH10 T ℓ` ($T > 0$) by vanishing endpoint trace at $t = 0$ and
$t = T$. -/
theorem mem_weightedH10_iff_intervalTraceL_eq_zero {T ℓ : ℝ} (hT : 0 < T) (u : WeightedH1 T ℓ) :
    u ∈ WeightedH10 T ℓ ↔
      TauCeti.W1p.intervalTraceL hT
        (u.toWkp : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) = 0 := by
  rw [mem_weightedH10_iff]
  exact TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by simp) hT u.toWkp

/-- `WeightedH10 T ℓ` is a closed subspace of `WeightedH1 T ℓ`. -/
theorem isClosed_weightedH10 (T ℓ : ℝ) [Fact (0 < ℓ)] :
    IsClosed (WeightedH10 T ℓ : Set (WeightedH1 T ℓ)) := by
  let f : WeightedH1 T ℓ →L[ℝ] TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2 :=
    (weightedHpToWkpCLE 0 T 1 ![1, ℓ]).toContinuousLinearMap
  have hpre : (WeightedH10 T ℓ : Set (WeightedH1 T ℓ)) =
      f ⁻¹' (TauCeti.w1p0Submodule volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2 :
        Set (TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2)) := by
    ext u
    rw [SetLike.mem_coe, mem_weightedH10_iff, Set.mem_preimage, SetLike.mem_coe]
    have hfu : f u = u.toWkp := weightedHpToWkpCLE_apply 0 T 1 ![1, ℓ] u
    rw [hfu]
    rfl
  rw [hpre]
  exact (TauCeti.w1p0Submodule volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2).isClosed.preimage f.continuous

/-- `WeightedH10 T ℓ` is a complete Hilbert space. -/
instance instCompleteSpaceWeightedH10 (T ℓ : ℝ) [Fact (0 < ℓ)] :
    CompleteSpace (WeightedH10 T ℓ) :=
  (isClosed_weightedH10 T ℓ).completeSpace_coe

/-- Continuous linear $L^2(0, T)$ value map on `WeightedH1 T ℓ`. -/
def weightedH1ValueCLM (T ℓ : ℝ) [Fact (0 < ℓ)] :
    WeightedH1 T ℓ →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  (wkpScalarDerivL 0 T 1 0).comp (weightedHpToWkpCLE 0 T 1 ![1, ℓ]).toContinuousLinearMap

@[simp, grind =]
theorem weightedH1ValueCLM_apply {T ℓ : ℝ} [Fact (0 < ℓ)] (u : WeightedH1 T ℓ) :
    weightedH1ValueCLM T ℓ u = wkpScalarDerivL 0 T 1 0 u.toWkp := by
  change (wkpScalarDerivL 0 T 1 0) ((weightedHpToWkpCLE 0 T 1 ![1, ℓ]) u) = _
  rw [weightedHpToWkpCLE_apply]

/-- Weak Dirichlet Helmholtz Riesz representer in $H^1_0(0, T; \ell)$ associated to an
$L^2(0, T)$ source $f$. -/
def helmholtzDirichletRiesz (T ℓ : ℝ) [Fact (0 < ℓ)]
    (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) : WeightedH10 T ℓ :=
  (InnerProductSpace.toDual ℝ (WeightedH10 T ℓ)).symm
    ((innerSL ℝ f).comp ((weightedH1ValueCLM T ℓ).comp (WeightedH10 T ℓ).subtypeL))

/-- Variational Riesz identity for `helmholtzDirichletRiesz` on `WeightedH10 T ℓ`. -/
@[simp↓, grind =]
theorem helmholtzDirichletRiesz_inner {T ℓ : ℝ} [Fact (0 < ℓ)]
    (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (φ' : WeightedH10 T ℓ) :
    ⟪helmholtzDirichletRiesz T ℓ f, φ'⟫_ℝ =
      ⟪f, wkpScalarDerivL 0 T 1 0 (φ' : WeightedH1 T ℓ).toWkp⟫_ℝ := by
  simp [helmholtzDirichletRiesz]

/-- Linearity of `helmholtzDirichletRiesz` under scalar multiplication. -/
theorem helmholtzDirichletRiesz_smul {T ℓ : ℝ} [Fact (0 < ℓ)] (c : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    helmholtzDirichletRiesz T ℓ (c • f) = c • helmholtzDirichletRiesz T ℓ f := by
  refine ext_inner_right ℝ fun φ' ↦ ?_
  rw [helmholtzDirichletRiesz_inner, inner_smul_left, inner_smul_left,
    helmholtzDirichletRiesz_inner]

/-- Expanded weak Helmholtz identity for `helmholtzDirichletRiesz` in terms of $L^2$ value and
weak first-derivative pairings. -/
theorem helmholtzDirichletRiesz_eq_dJr {T ℓ : ℝ} [Fact (0 < ℓ)]
    (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (φ' : WeightedH10 T ℓ) :
    ⟪wkpScalarDerivL 0 T 1 0 (helmholtzDirichletRiesz T ℓ f : WeightedH1 T ℓ).toWkp,
        wkpScalarDerivL 0 T 1 0 (φ' : WeightedH1 T ℓ).toWkp⟫_ℝ +
      ℓ ^ 2 *
        ⟪wkpScalarDerivL 0 T 1 1 (helmholtzDirichletRiesz T ℓ f : WeightedH1 T ℓ).toWkp,
          wkpScalarDerivL 0 T 1 1 (φ' : WeightedH1 T ℓ).toWkp⟫_ℝ =
      ⟪f, wkpScalarDerivL 0 T 1 0 (φ' : WeightedH1 T ℓ).toWkp⟫_ℝ := by
  rw [← WeightedH1.inner_eq]; exact helmholtzDirichletRiesz_inner f φ'

/-- Uniqueness of the weak Dirichlet Helmholtz Riesz representer in `WeightedH10 T ℓ`. -/
theorem helmholtzDirichletRiesz_unique {T ℓ : ℝ} [Fact (0 < ℓ)]
    (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) {g : WeightedH10 T ℓ}
    (hg : ∀ φ' : WeightedH10 T ℓ,
      ⟪g, φ'⟫_ℝ = ⟪f, wkpScalarDerivL 0 T 1 0 (φ' : WeightedH1 T ℓ).toWkp⟫_ℝ) :
    g = helmholtzDirichletRiesz T ℓ f :=
  ext_inner_right ℝ fun φ' ↦ (hg φ').trans (helmholtzDirichletRiesz_inner f φ').symm

/-- `helmholtzDirichletRiesz` has vanishing endpoint trace at $t = 0$ and $t = T$. -/
theorem helmholtzDirichletRiesz_trace_eq_zero {T ℓ : ℝ} (hT : 0 < T) [Fact (0 < ℓ)]
    (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    TauCeti.W1p.intervalTraceL hT
      ((helmholtzDirichletRiesz T ℓ f : WeightedH1 T ℓ).toWkp :
        TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) = 0 :=
  (mem_weightedH10_iff_intervalTraceL_eq_zero hT _).1 (helmholtzDirichletRiesz T ℓ f).2

/-- Weak Neumann Helmholtz Riesz representer on the full space $H^1(0, T; \ell)$ associated to
an $L^2(0, T)$ source $f$. -/
def helmholtzNeumannRiesz (T ℓ : ℝ) [Fact (0 < ℓ)]
    (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) : WeightedH1 T ℓ :=
  (InnerProductSpace.toDual ℝ (WeightedH1 T ℓ)).symm
    ((innerSL ℝ f).comp (weightedH1ValueCLM T ℓ))

/-- Variational Riesz identity for `helmholtzNeumannRiesz` against arbitrary perturbations
$\phi' \in H^1(0, T; \ell)$. -/
@[simp, grind =]
theorem helmholtzNeumannRiesz_inner {T ℓ : ℝ} [Fact (0 < ℓ)]
    (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (φ' : WeightedH1 T ℓ) :
    ⟪helmholtzNeumannRiesz T ℓ f, φ'⟫_ℝ =
      ⟪f, wkpScalarDerivL 0 T 1 0 φ'.toWkp⟫_ℝ := by
  simp [helmholtzNeumannRiesz]

/-- Linearity of `helmholtzNeumannRiesz` under scalar multiplication. -/
theorem helmholtzNeumannRiesz_smul {T ℓ : ℝ} [Fact (0 < ℓ)] (c : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    helmholtzNeumannRiesz T ℓ (c • f) = c • helmholtzNeumannRiesz T ℓ f := by
  refine ext_inner_right ℝ fun φ' ↦ ?_
  rw [helmholtzNeumannRiesz_inner, inner_smul_left, inner_smul_left,
    helmholtzNeumannRiesz_inner]

/-- Uniqueness of the weak Neumann Helmholtz Riesz representer in `WeightedH1 T ℓ`. -/
theorem helmholtzNeumannRiesz_unique {T ℓ : ℝ} [Fact (0 < ℓ)]
    (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) {g : WeightedH1 T ℓ}
    (hg : ∀ φ' : WeightedH1 T ℓ, ⟪g, φ'⟫_ℝ = ⟪f, wkpScalarDerivL 0 T 1 0 φ'.toWkp⟫_ℝ) :
    g = helmholtzNeumannRiesz T ℓ f :=
  ext_inner_right ℝ fun φ' ↦ (hg φ').trans (helmholtzNeumannRiesz_inner f φ').symm

/-! #### Classical $C^2([0, T])$ Helmholtz Dirichlet and Neumann BVPs -/

/-- Classical $C^2([0, T])$ homogeneous Dirichlet Helmholtz boundary-value problem:
$(1 - \ell^2 d^2/dt^2) g = f$ on $(0, T)$ with $g(0) = g(T) = 0$. -/
def SolvesHelmholtzDirichletBVP (T ℓ : ℝ) (f g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 g (Icc 0 T) ∧
    (∀ t ∈ Ioo 0 T, g t - ℓ ^ 2 * iteratedDerivWithin 2 g (Icc 0 T) t = f t) ∧
    g 0 = 0 ∧ g T = 0

theorem solvesHelmholtzDirichletBVP_def (T ℓ : ℝ) (f g : ℝ → ℝ) :
    SolvesHelmholtzDirichletBVP T ℓ f g ↔
      ContDiffOn ℝ 2 g (Icc 0 T) ∧
        (∀ t ∈ Ioo 0 T, g t - ℓ ^ 2 * iteratedDerivWithin 2 g (Icc 0 T) t = f t) ∧
        g 0 = 0 ∧ g T = 0 := by rfl

/-- Classical $C^2([0, T])$ homogeneous Neumann Helmholtz boundary-value problem:
$(1 - \ell^2 d^2/dt^2) g = f$ on $(0, T)$ with $g'(0) = g'(T) = 0$. -/
def SolvesHelmholtzNeumannBVP (T ℓ : ℝ) (f g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 g (Icc 0 T) ∧
    (∀ t ∈ Ioo 0 T, g t - ℓ ^ 2 * iteratedDerivWithin 2 g (Icc 0 T) t = f t) ∧
    derivWithin g (Icc 0 T) 0 = 0 ∧ derivWithin g (Icc 0 T) T = 0

theorem solvesHelmholtzNeumannBVP_def (T ℓ : ℝ) (f g : ℝ → ℝ) :
    SolvesHelmholtzNeumannBVP T ℓ f g ↔
      ContDiffOn ℝ 2 g (Icc 0 T) ∧
        (∀ t ∈ Ioo 0 T, g t - ℓ ^ 2 * iteratedDerivWithin 2 g (Icc 0 T) t = f t) ∧
        derivWithin g (Icc 0 T) 0 = 0 ∧ derivWithin g (Icc 0 T) T = 0 := by rfl

/-- Smoothness projection from `SolvesHelmholtzDirichletBVP`. -/
theorem SolvesHelmholtzDirichletBVP.contDiffOn {T ℓ : ℝ} {f g : ℝ → ℝ}
    (hg : SolvesHelmholtzDirichletBVP T ℓ f g) : ContDiffOn ℝ 2 g (Icc 0 T) := by
  rw [solvesHelmholtzDirichletBVP_def] at hg; exact hg.1

/-- If $f$ is continuous on $[0, T]$ ($T > 0$), the Helmholtz ODE holds up to both endpoints. -/
theorem SolvesHelmholtzDirichletBVP.eqOn_Icc {T ℓ : ℝ} {f g : ℝ → ℝ} (hT : 0 < T)
    (hg : SolvesHelmholtzDirichletBVP T ℓ f g) (hf : ContinuousOn f (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, g t - ℓ ^ 2 * iteratedDerivWithin 2 g (Icc 0 T) t = f t := by
  rw [solvesHelmholtzDirichletBVP_def] at hg
  have hlhs : ContinuousOn (fun t ↦ g t - ℓ ^ 2 * iteratedDerivWithin 2 g (Icc 0 T) t) (Icc 0 T) :=
    hg.1.continuousOn.sub (continuousOn_const.mul
      (hg.1.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hT)))
  have hcl : closure (Ioo 0 T) = Icc 0 T := closure_Ioo hT.ne
  exact Set.EqOn.of_subset_closure hg.2.1 hlhs hf Ioo_subset_Icc_self (hcl ▸ subset_rfl)

private theorem helmholtz_ibp_with_boundary {T ℓ : ℝ} (hT : 0 < T) {f g φ' : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Icc 0 T))
    (hode : ∀ t ∈ Ioo 0 T, g t - ℓ ^ 2 * iteratedDerivWithin 2 g (Icc 0 T) t = f t)
    (hφ : ContDiffOn ℝ 1 φ' (Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, f t * φ' t =
      (∫ t in (0 : ℝ)..T, g t * φ' t) +
        ℓ ^ 2 * (∫ t in (0 : ℝ)..T, derivWithin g (Icc 0 T) t * derivWithin φ' (Icc 0 T) t) -
        ℓ ^ 2 * (derivWithin g (Icc 0 T) T * φ' T - derivWithin g (Icc 0 T) 0 * φ' 0) := by
  have hs : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hae : ∫ t in (0 : ℝ)..T, f t * φ' t =
      ∫ t in (0 : ℝ)..T, (g t - ℓ ^ 2 * iteratedDerivWithin 2 g (Icc 0 T) t) * φ' t := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using by rw [hode t ht]
  rw [hae]
  have hgφ : IntervalIntegrable (fun t ↦ g t * φ' t) volume 0 T :=
    (hg.continuousOn.mul hφ.continuousOn).intervalIntegrable_of_Icc hT.le
  have hd2φ : IntervalIntegrable
      (fun t ↦ iteratedDerivWithin 2 g (Icc 0 T) t * φ' t) volume 0 T :=
    ((hg.continuousOn_iteratedDerivWithin le_rfl hs).mul
      hφ.continuousOn).intervalIntegrable_of_Icc hT.le
  have hsub : (fun t ↦ (g t - ℓ ^ 2 * iteratedDerivWithin 2 g (Icc 0 T) t) * φ' t) =
      fun t ↦ g t * φ' t - ℓ ^ 2 * (iteratedDerivWithin 2 g (Icc 0 T) t * φ' t) :=
    funext fun _ ↦ by ring
  rw [hsub, intervalIntegral.integral_sub hgφ (hd2φ.const_mul (ℓ ^ 2)),
    intervalIntegral.integral_const_mul]
  have hibp := ibp_iteratedDerivWithin hT (j := 1) (k := 0) hg hφ
  simp only [Nat.reduceAdd, iteratedDerivWithin_one, iteratedDerivWithin_zero] at hibp
  rw [hibp]; ring

/-- Classical integration by parts for a Dirichlet Helmholtz solution against any $C^1([0, T])$
perturbation $\phi'$ vanishing at $t = 0$ and $t = T$. -/
theorem helmholtzDirichlet_ibp {T ℓ : ℝ} (hT : 0 < T) {f g φ' : ℝ → ℝ}
    (hg : SolvesHelmholtzDirichletBVP T ℓ f g) (hφ : ContDiffOn ℝ 1 φ' (Icc 0 T))
    (hφ0 : φ' 0 = 0) (hφT : φ' T = 0) :
    ∫ t in (0 : ℝ)..T, f t * φ' t =
      (∫ t in (0 : ℝ)..T, g t * φ' t) +
        ℓ ^ 2 * ∫ t in (0 : ℝ)..T, derivWithin g (Icc 0 T) t * derivWithin φ' (Icc 0 T) t := by
  rw [solvesHelmholtzDirichletBVP_def] at hg
  rw [helmholtz_ibp_with_boundary hT hg.1 hg.2.1 hφ, hφ0, hφT]; ring

/-- Classical integration by parts for a homogeneous Neumann Helmholtz solution against any
arbitrary $C^1([0, T])$ perturbation $\phi'$ without endpoint restrictions. -/
theorem helmholtzNeumann_ibp {T ℓ : ℝ} (hT : 0 < T) {f g φ' : ℝ → ℝ}
    (hg : SolvesHelmholtzNeumannBVP T ℓ f g) (hφ : ContDiffOn ℝ 1 φ' (Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, f t * φ' t =
      (∫ t in (0 : ℝ)..T, g t * φ' t) +
        ℓ ^ 2 * ∫ t in (0 : ℝ)..T, derivWithin g (Icc 0 T) t * derivWithin φ' (Icc 0 T) t := by
  rw [solvesHelmholtzNeumannBVP_def] at hg
  rw [helmholtz_ibp_with_boundary hT hg.1 hg.2.1 hφ, hg.2.2.1, hg.2.2.2]; ring

private theorem helmholtz_energy_zero_eqOn {T ℓ : ℝ} (hT : 0 < T) {d : ℝ → ℝ}
    (hd : ContDiffOn ℝ 1 d (Icc 0 T))
    (hibp : 0 = (∫ t in (0 : ℝ)..T, d t * d t) +
      ℓ ^ 2 * ∫ t in (0 : ℝ)..T, derivWithin d (Icc 0 T) t * derivWithin d (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, d t = 0 := by
  have h1 : (∫ t in (0 : ℝ)..T, d t * d t) = ∫ t in (0 : ℝ)..T, d t ^ 2 :=
    intervalIntegral.integral_congr fun _ _ ↦ (sq _).symm
  have h2 : (∫ t in (0 : ℝ)..T, derivWithin d (Icc 0 T) t * derivWithin d (Icc 0 T) t) =
      ∫ t in (0 : ℝ)..T, derivWithin d (Icc 0 T) t ^ 2 :=
    intervalIntegral.integral_congr fun _ _ ↦ (sq _).symm
  rw [h1, h2] at hibp
  have hn1 : 0 ≤ ∫ t in (0 : ℝ)..T, d t ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hn2 : 0 ≤ ℓ ^ 2 * ∫ t in (0 : ℝ)..T, derivWithin d (Icc 0 T) t ^ 2 :=
    mul_nonneg (sq_nonneg ℓ) (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)
  exact eqOn_Icc_of_integral_sq_eq_zero hT hd.continuousOn (by linarith)

/-- Classical uniqueness on $[0, T]$ for `SolvesHelmholtzDirichletBVP`. -/
theorem SolvesHelmholtzDirichletBVP.unique {T ℓ : ℝ} (hT : 0 < T) {f g₁ g₂ : ℝ → ℝ}
    (hg₁ : SolvesHelmholtzDirichletBVP T ℓ f g₁)
    (hg₂ : SolvesHelmholtzDirichletBVP T ℓ f g₂) :
    EqOn g₁ g₂ (Icc 0 T) := by
  rw [solvesHelmholtzDirichletBVP_def] at hg₁ hg₂
  have hs : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hd : SolvesHelmholtzDirichletBVP T ℓ (fun _ ↦ 0) (g₁ - g₂) := by
    rw [solvesHelmholtzDirichletBVP_def]
    refine ⟨hg₁.1.sub hg₂.1, fun t ht ↦ ?_, by simp [hg₁.2.2.1, hg₂.2.2.1],
      by simp [hg₁.2.2.2, hg₂.2.2.2]⟩
    have hsub := iteratedDerivWithin_sub (Ioo_subset_Icc_self ht) hs
      (hg₁.1 t (Ioo_subset_Icc_self ht)) (hg₂.1 t (Ioo_subset_Icc_self ht))
    simp only [Pi.sub_apply] at hsub ⊢; rw [hsub]; linarith [hg₁.2.1 t ht, hg₂.2.1 t ht]
  have hibp := helmholtzDirichlet_ibp hT hd ((hg₁.1.sub hg₂.1).of_le (by norm_num))
    (by simp [hg₁.2.2.1, hg₂.2.2.1]) (by simp [hg₁.2.2.2, hg₂.2.2.2])
  simp only [zero_mul, intervalIntegral.integral_zero] at hibp
  have heq := helmholtz_energy_zero_eqOn hT ((hg₁.1.sub hg₂.1).of_le (by norm_num)) hibp
  exact fun t ht ↦ sub_eq_zero.1 (heq t ht)

/-- Classical uniqueness on $[0, T]$ for `SolvesHelmholtzNeumannBVP`. -/
theorem SolvesHelmholtzNeumannBVP.unique {T ℓ : ℝ} (hT : 0 < T) {f g₁ g₂ : ℝ → ℝ}
    (hg₁ : SolvesHelmholtzNeumannBVP T ℓ f g₁)
    (hg₂ : SolvesHelmholtzNeumannBVP T ℓ f g₂) :
    EqOn g₁ g₂ (Icc 0 T) := by
  rw [solvesHelmholtzNeumannBVP_def] at hg₁ hg₂
  have hs : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hd : SolvesHelmholtzNeumannBVP T ℓ (fun _ ↦ 0) (g₁ - g₂) := by
    rw [solvesHelmholtzNeumannBVP_def]
    have hd0 : derivWithin (g₁ - g₂) (Icc 0 T) 0 = 0 := by
      simpa [hg₁.2.2.1, hg₂.2.2.1] using iteratedDerivWithin_sub (n := 1) (left_mem_Icc.2 hT.le) hs
        ((hg₁.1 0 (left_mem_Icc.2 hT.le)).of_le (by norm_num))
        ((hg₂.1 0 (left_mem_Icc.2 hT.le)).of_le (by norm_num))
    have hdT : derivWithin (g₁ - g₂) (Icc 0 T) T = 0 := by
      simpa [hg₁.2.2.2, hg₂.2.2.2] using iteratedDerivWithin_sub (n := 1) (right_mem_Icc.2 hT.le) hs
        ((hg₁.1 T (right_mem_Icc.2 hT.le)).of_le (by norm_num))
        ((hg₂.1 T (right_mem_Icc.2 hT.le)).of_le (by norm_num))
    refine ⟨hg₁.1.sub hg₂.1, fun t ht ↦ ?_, hd0, hdT⟩
    have hsub := iteratedDerivWithin_sub (Ioo_subset_Icc_self ht) hs
      (hg₁.1 t (Ioo_subset_Icc_self ht)) (hg₂.1 t (Ioo_subset_Icc_self ht))
    simp only [Pi.sub_apply] at hsub ⊢; rw [hsub]; linarith [hg₁.2.1 t ht, hg₂.2.1 t ht]
  have hibp := helmholtzNeumann_ibp hT hd ((hg₁.1.sub hg₂.1).of_le (by norm_num))
  simp only [zero_mul, intervalIntegral.integral_zero] at hibp
  have heq := helmholtz_energy_zero_eqOn hT ((hg₁.1.sub hg₂.1).of_le (by norm_num)) hibp
  exact fun t ht ↦ sub_eq_zero.1 (heq t ht)

/-! #### Explicit Hyperbolic Green's / Variation-of-Parameters Classical Existence -/

private theorem hasDerivAt_sinh_div (ℓ t : ℝ) :
    HasDerivAt (fun s ↦ Real.sinh (s / ℓ)) (ℓ⁻¹ * Real.cosh (t / ℓ)) t := by
  have hd : HasDerivAt (fun s ↦ s / ℓ) ℓ⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const ℓ⁻¹
  simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_sinh (t / ℓ)).comp t hd

private theorem hasDerivAt_cosh_div (ℓ t : ℝ) :
    HasDerivAt (fun s ↦ Real.cosh (s / ℓ)) (ℓ⁻¹ * Real.sinh (t / ℓ)) t := by
  have hd : HasDerivAt (fun s ↦ s / ℓ) ℓ⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const ℓ⁻¹
  simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_cosh (t / ℓ)).comp t hd

/-- Explicit hyperbolic Green's / variation-of-parameters solution of the Dirichlet Helmholtz BVP
on $[0, T]$. -/
def helmholtzDirichletGreenSol (T ℓ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  let fExt := fun s ↦ f (projIcc 0 (max 0 T) (le_max_left 0 T) s)
  let gp := fun r ↦ -ℓ⁻¹ *
    (Real.sinh (r / ℓ) * (∫ s in (0 : ℝ)..r, Real.cosh (s / ℓ) * fExt s) -
      Real.cosh (r / ℓ) * (∫ s in (0 : ℝ)..r, Real.sinh (s / ℓ) * fExt s))
  gp t - (gp T / Real.sinh (T / ℓ)) * Real.sinh (t / ℓ)

private theorem helmholtzParticular_contDiff_and_ode {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    let fExt := fun s ↦ f (projIcc 0 (max 0 T) (le_max_left 0 T) s)
    let gp := fun r ↦ -ℓ⁻¹ *
      (Real.sinh (r / ℓ) * (∫ s in (0 : ℝ)..r, Real.cosh (s / ℓ) * fExt s) -
        Real.cosh (r / ℓ) * (∫ s in (0 : ℝ)..r, Real.sinh (s / ℓ) * fExt s))
    ContDiff ℝ 2 gp ∧ gp 0 = 0 ∧ deriv gp 0 = 0 ∧
      ∀ t : ℝ, gp t - ℓ ^ 2 * iteratedDeriv 2 gp t = fExt t := by
  intro fExt gp
  have hmax : max 0 T = T := max_eq_right hT.le
  have hfExt : Continuous fExt := by
    have hfmax : ContinuousOn f (Icc 0 (max 0 T)) := by rwa [hmax]
    exact hfmax.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (projIcc 0 (max 0 T) (le_max_left 0 T) s).2
  set A : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, Real.cosh (s / ℓ) * fExt s
  set B : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, Real.sinh (s / ℓ) * fExt s
  have hcA : Continuous (fun s ↦ Real.cosh (s / ℓ) * fExt s) :=
    (Real.continuous_cosh.comp (continuous_id.div_const ℓ)).mul hfExt
  have hcB : Continuous (fun s ↦ Real.sinh (s / ℓ) * fExt s) :=
    (Real.continuous_sinh.comp (continuous_id.div_const ℓ)).mul hfExt
  have hA_cd : ContDiff ℝ 1 A := contDiff_primitive_zero (n := 0) (contDiff_zero.2 hcA)
  have hB_cd : ContDiff ℝ 1 B := contDiff_primitive_zero (n := 0) (contDiff_zero.2 hcB)
  have hS_cd : ContDiff ℝ 2 (fun r ↦ Real.sinh (r / ℓ)) :=
    Real.contDiff_sinh.comp (contDiff_id.div_const ℓ)
  have hC_cd : ContDiff ℝ 2 (fun r ↦ Real.cosh (r / ℓ)) :=
    Real.contDiff_cosh.comp (contDiff_id.div_const ℓ)
  have hd1 : ∀ r : ℝ, HasDerivAt gp
      (-(ℓ⁻¹ ^ 2) * (Real.cosh (r / ℓ) * A r - Real.sinh (r / ℓ) * B r)) r := fun r ↦ by
    have h1 := (hasDerivAt_sinh_div ℓ r).mul (hasDerivAt_primitive_zero hcA r)
    have h2 := (hasDerivAt_cosh_div ℓ r).mul (hasDerivAt_primitive_zero hcB r)
    convert (h1.sub h2).const_mul (-ℓ⁻¹) using 1; ring
  have hgp_deriv : deriv gp =
      fun r ↦ -(ℓ⁻¹ ^ 2) * (Real.cosh (r / ℓ) * A r - Real.sinh (r / ℓ) * B r) :=
    funext fun r ↦ (hd1 r).deriv
  have hgp_cd : ContDiff ℝ 2 gp := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun r ↦ (hd1 r).differentiableAt, by simp, ?_⟩
    rw [hgp_deriv]
    exact contDiff_const.mul ((hC_cd.of_le (by norm_num)).mul hA_cd |>.sub
      ((hS_cd.of_le (by norm_num)).mul hB_cd))
  have hd2 : ∀ r : ℝ, HasDerivAt (deriv gp) (ℓ⁻¹ ^ 2 * gp r - ℓ⁻¹ ^ 2 * fExt r) r := fun r ↦ by
    rw [hgp_deriv]
    have h1 := (hasDerivAt_cosh_div ℓ r).mul (hasDerivAt_primitive_zero hcA r)
    have h2 := (hasDerivAt_sinh_div ℓ r).mul (hasDerivAt_primitive_zero hcB r)
    convert (h1.sub h2).const_mul (-(ℓ⁻¹ ^ 2)) using 1
    have hcs : Real.cosh (r / ℓ) ^ 2 - Real.sinh (r / ℓ) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    dsimp only [gp]
    change ℓ⁻¹ ^ 2 * (-ℓ⁻¹ * (Real.sinh (r / ℓ) * A r - Real.cosh (r / ℓ) * B r)) -
        ℓ⁻¹ ^ 2 * fExt r =
      -(ℓ⁻¹ ^ 2) * (ℓ⁻¹ * Real.sinh (r / ℓ) * A r + Real.cosh (r / ℓ) *
        (Real.cosh (r / ℓ) * fExt r) -
        (ℓ⁻¹ * Real.cosh (r / ℓ) * B r + Real.sinh (r / ℓ) * (Real.sinh (r / ℓ) * fExt r)))
    linear_combination (ℓ⁻¹ ^ 2 * fExt r) * hcs
  refine ⟨hgp_cd, by simp [gp], by rw [hgp_deriv]; simp [A, B], fun t ↦ ?_⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, (hd2 t).deriv]
  field_simp [hℓ.ne']; ring

/-- Classical existence of a $C^2([0, T])$ solution to `SolvesHelmholtzDirichletBVP` for any
continuous source $f$ on $[0, T]$ ($T > 0$, $\ell > 0$). -/
theorem helmholtzDirichletGreenSol_solves {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) :
    SolvesHelmholtzDirichletBVP T ℓ f (helmholtzDirichletGreenSol T ℓ f) ∧
      ContDiff ℝ 2 (helmholtzDirichletGreenSol T ℓ f) := by
  obtain ⟨hgp_cd, hgp0, _, hgp_ode⟩ := helmholtzParticular_contDiff_and_ode hT hℓ hf
  set fExt := fun s ↦ f (projIcc 0 (max 0 T) (le_max_left 0 T) s)
  set gp := fun r ↦ -ℓ⁻¹ *
    (Real.sinh (r / ℓ) * (∫ s in (0 : ℝ)..r, Real.cosh (s / ℓ) * fExt s) -
      Real.cosh (r / ℓ) * (∫ s in (0 : ℝ)..r, Real.sinh (s / ℓ) * fExt s))
  set c := gp T / Real.sinh (T / ℓ)
  have hS_cd : ContDiff ℝ 2 (fun r ↦ Real.sinh (r / ℓ)) :=
    Real.contDiff_sinh.comp (contDiff_id.div_const ℓ)
  have hg_cd : ContDiff ℝ 2 (helmholtzDirichletGreenSol T ℓ f) :=
    hgp_cd.sub (contDiff_const.mul hS_cd)
  have hsinh_pos : 0 < Real.sinh (T / ℓ) := Real.sinh_pos_iff.2 (div_pos hT hℓ)
  have hS_d2 : ∀ t : ℝ, iteratedDeriv 2 (fun r ↦ Real.sinh (r / ℓ)) t =
      ℓ⁻¹ ^ 2 * Real.sinh (t / ℓ) := fun t ↦ by
    have hd1 : deriv (fun r ↦ Real.sinh (r / ℓ)) = fun r ↦ ℓ⁻¹ * Real.cosh (r / ℓ) :=
      funext fun r ↦ (hasDerivAt_sinh_div ℓ r).deriv
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
    rw [((hasDerivAt_cosh_div ℓ t).const_mul ℓ⁻¹).deriv]; ring
  refine ⟨?_, hg_cd⟩
  rw [solvesHelmholtzDirichletBVP_def]
  refine ⟨hg_cd.contDiffOn, fun t ht ↦ ?_, by change gp 0 - c * Real.sinh (0 / ℓ) = 0; simp [hgp0],
    by change gp T - (gp T / Real.sinh (T / ℓ)) * Real.sinh (T / ℓ) = 0;
       rw [div_mul_cancel₀ _ hsinh_pos.ne', sub_self]⟩
  have hwithin := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT)
    hg_cd.contDiffAt (Ioo_subset_Icc_self ht)
  rw [hwithin]
  change (gp t - c * Real.sinh (t / ℓ)) -
      ℓ ^ 2 * iteratedDeriv 2 (gp - fun r ↦ c * Real.sinh (r / ℓ)) t = f t
  have hsub : iteratedDeriv 2 (gp - fun r ↦ c * Real.sinh (r / ℓ)) t =
      iteratedDeriv 2 gp t - c * iteratedDeriv 2 (fun r ↦ Real.sinh (r / ℓ)) t := by
    have h1 := iteratedDerivWithin_sub (x := t) (s := univ) trivial uniqueDiffOn_univ
      hgp_cd.contDiffAt.contDiffWithinAt
      (contDiff_const.mul hS_cd :
        ContDiff ℝ 2 fun r ↦ c * Real.sinh (r / ℓ)).contDiffAt.contDiffWithinAt
    simp only [iteratedDerivWithin_univ] at h1
    have hcmul : iteratedDeriv 2 (fun r ↦ c * Real.sinh (r / ℓ)) t =
        c * iteratedDeriv 2 (fun r ↦ Real.sinh (r / ℓ)) t := by
      rw [← iteratedDerivWithin_univ, iteratedDerivWithin_const_mul_field, iteratedDerivWithin_univ]
    rw [h1, hcmul]
  rw [hsub, hS_d2 t]
  have hcancel : ℓ ^ 2 * (ℓ⁻¹ ^ 2 * Real.sinh (t / ℓ)) = Real.sinh (t / ℓ) := by
    field_simp [hℓ.ne']
  have hft : fExt t = f t := by
    have hmax : max 0 T = T := max_eq_right hT.le
    have htmax : t ∈ Icc 0 (max 0 T) := hmax.symm ▸ Ioo_subset_Icc_self ht
    have hp : (projIcc 0 (max 0 T) (le_max_left 0 T) t : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem (le_max_left 0 T) htmax)
    simp [fExt, hp]
  have hode := hgp_ode t; rw [hft] at hode
  calc
    gp t - c * Real.sinh (t / ℓ) -
        ℓ ^ 2 * (iteratedDeriv 2 gp t - c * (ℓ⁻¹ ^ 2 * Real.sinh (t / ℓ)))
        = gp t - ℓ ^ 2 * iteratedDeriv 2 gp t +
            c * (ℓ ^ 2 * (ℓ⁻¹ ^ 2 * Real.sinh (t / ℓ)) - Real.sinh (t / ℓ)) := by ring
    _ = f t := by rw [hcancel, hode]; ring

/-- Existence of a classical $C^2([0, T])$ solution to `SolvesHelmholtzDirichletBVP` for every
continuous right-hand side $f$ on $[0, T]$ ($T > 0$, $\ell > 0$). -/
theorem exists_solvesHelmholtzDirichletBVP {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) :
    ∃ g : ℝ → ℝ, SolvesHelmholtzDirichletBVP T ℓ f g :=
  ⟨helmholtzDirichletGreenSol T ℓ f, (helmholtzDirichletGreenSol_solves hT hℓ hf).1⟩

/-- Every classical solution of `SolvesHelmholtzDirichletBVP` embeds into `WeightedH10 T ℓ` as the
exact weak Riesz representer `helmholtzDirichletRiesz`. -/
theorem ofContDiffOnWeightedHp_eq_helmholtzDirichletRiesz {T ℓ : ℝ} (hT : 0 < T) [Fact (0 < ℓ)]
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) (hg : SolvesHelmholtzDirichletBVP T ℓ f g) :
    ∃ hg0 : ofContDiffOnWeightedHp hT ![1, ℓ] g (hg.contDiffOn.of_le (by norm_num)) ∈
        WeightedH10 T ℓ,
      (⟨ofContDiffOnWeightedHp hT ![1, ℓ] g (hg.contDiffOn.of_le (by norm_num)), hg0⟩ :
        WeightedH10 T ℓ) =
        helmholtzDirichletRiesz T ℓ ((memLp_two_of_continuousOn_Icc hf).toLp f) := by
  have hg' := hg; rw [solvesHelmholtzDirichletBVP_def] at hg'
  have hs : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  set gH1 : WeightedH1 T ℓ :=
    ofContDiffOnWeightedHp (p := 1) hT ![1, ℓ] g (hg.contDiffOn.of_le (by norm_num))
  set gW1 : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2 := gH1.toWkp
  let gMap : C(Icc 0 T, ℝ) := ⟨fun t ↦ g t.1, hg'.1.continuousOn.domRestrict⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL hT gW1 = gMap := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    have hv := value_ofContDiffOnWeightedHp_ae (p := 1) hT ![1, ℓ] g
      (hg.contDiffOn.of_le (by norm_num))
    rw [TauCeti.Wkp.value_one] at hv
    filter_upwards [hv, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem hT.le (Ioo_subset_Icc_self htI)]; rfl
  have hg0 : gH1 ∈ WeightedH10 T ℓ := by
    rw [mem_weightedH10_iff_intervalTraceL_eq_zero hT]
    change TauCeti.W1p.intervalTraceL hT gW1 = 0
    rw [TauCeti.W1p.intervalTraceL_apply, hrep]; exact Prod.ext hg'.2.2.1 hg'.2.2.2
  refine ⟨hg0, helmholtzDirichletRiesz_unique _ fun φ' ↦ ?_⟩
  set uφ : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2 := (φ' : WeightedH1 T ℓ).toWkp
  have huφ_trace : TauCeti.W1p.intervalTraceL hT uφ = 0 :=
    (mem_weightedH10_iff_intervalTraceL_eq_zero hT _).1 φ'.2
  have hg'_cd : ContDiffOn ℝ 1 (derivWithin g (Icc 0 T)) (Icc 0 T) := by
    simpa only [iteratedDerivWithin_one] using
      ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hs).1 hg'.1).2
  set g'H1 : WeightedH1 T ℓ :=
    ofContDiffOnWeightedHp (p := 1) hT ![1, ℓ] (derivWithin g (Icc 0 T)) hg'_cd
  set g'W1 : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2 := g'H1.toWkp
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hT g'W1 uφ
  rw [huφ_trace] at hibp
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, sub_self, zero_sub] at hibp
  let g'Map : C(Icc 0 T, ℝ) :=
    ⟨fun t ↦ derivWithin g (Icc 0 T) t.1, hg'_cd.continuousOn.domRestrict⟩
  have hg'rep : TauCeti.W1p.intervalRepresentativeL hT g'W1 = g'Map := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    have hv := value_ofContDiffOnWeightedHp_ae (p := 1) hT ![1, ℓ] (derivWithin g (Icc 0 T)) hg'_cd
    rw [TauCeti.Wkp.value_one] at hv
    filter_upwards [hv, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem hT.le (Ioo_subset_Icc_self htI)]; rfl
  change ⟪gH1, (φ' : WeightedH1 T ℓ)⟫_ℝ = _
  rw [WeightedH1.inner_eq, L2.inner_def, L2.inner_def, L2.inner_def]
  have hfLp := (memLp_two_of_continuousOn_Icc hf).coeFn_toLp
  have hg0_ae := wkpScalarDerivL_ofContDiffOnWeightedHp_ae (p := 1) hT ![1, ℓ] g
    (hg.contDiffOn.of_le (by norm_num)) 0
  have hg1_ae := wkpScalarDerivL_ofContDiffOnWeightedHp_ae (p := 1) hT ![1, ℓ] g
    (hg.contDiffOn.of_le (by norm_num)) 1
  have hg'1_ae := wkpScalarDerivL_ofContDiffOnWeightedHp_ae (p := 1) hT ![1, ℓ]
    (derivWithin g (Icc 0 T)) hg'_cd 1
  have huφ_val := TauCeti.W1p.value_ae_eq_intervalRepresentativeL hT uφ
  have hterm1 : ∫ t, ⟪wkpScalarDerivL 0 T 1 0 gH1.toWkp t, wkpScalarDerivL 0 T 1 0 uφ t⟫_ℝ
      ∂volume.restrict (Ioo 0 T) =
      ∫ t in (0 : ℝ)..T, g t * TauCeti.W1p.intervalRepresentativeL hT uφ (projIcc 0 T hT.le t) := by
    rw [intervalIntegral.integral_of_le hT.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hg0_ae, huφ_val] with t hgt hφt
    have hv : wkpScalarDerivL 0 T 1 0 uφ t = TauCeti.W1p.value uφ t := by
      rw [wkpScalarDerivL_zero_apply, TauCeti.Wkp.value_one]
    rw [hv, hgt, hφt]; simp [iteratedDerivWithin_zero, RCLike.inner_apply, mul_comm]
  have hterm2 : ∫ t, ⟪wkpScalarDerivL 0 T 1 1 gH1.toWkp t, wkpScalarDerivL 0 T 1 1 uφ t⟫_ℝ
      ∂volume.restrict (Ioo 0 T) =
      -∫ t in (0 : ℝ)..T, iteratedDerivWithin 2 g (Icc 0 T) t *
        TauCeti.W1p.intervalRepresentativeL hT uφ (projIcc 0 T hT.le t) := by
    have hlhs : ∫ t, ⟪wkpScalarDerivL 0 T 1 1 gH1.toWkp t, wkpScalarDerivL 0 T 1 1 uφ t⟫_ℝ
        ∂volume.restrict (Ioo 0 T) =
        ∫ t in (0 : ℝ)..T,
          TauCeti.W1p.intervalRepresentativeL hT g'W1 (projIcc 0 T hT.le t) *
            TauCeti.W1p.gradient uφ t := by
      rw [intervalIntegral.integral_of_le hT.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hg1_ae, ae_restrict_mem measurableSet_Ioo] with t hgt htI
      have hv1 : wkpScalarDerivL 0 T 1 1 uφ t = TauCeti.W1p.gradient uφ t := by
        rw [wkpScalarDerivL_one_one_apply]
      rw [hv1, hgt, hg'rep, projIcc_of_mem hT.le (Ioo_subset_Icc_self htI)]
      simp only [Fin.val_one, iteratedDerivWithin_one, RCLike.inner_apply, conj_trivial]
      exact mul_comm _ _
    rw [hlhs, hibp, neg_inj, intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_of_le hT.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hg'1_ae] with t hgt
    rw [wkpScalarDerivL_one_one_apply] at hgt
    simp only [Fin.val_one, iteratedDerivWithin_one] at hgt
    rw [hgt, show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ', iteratedDerivWithin_one]
  have hrhs : ∫ t,
      ⟪((memLp_two_of_continuousOn_Icc hf).toLp f) t,
        wkpScalarDerivL 0 T 1 0 uφ t⟫_ℝ ∂volume.restrict (Ioo 0 T) =
      ∫ t in (0 : ℝ)..T,
        (g t - ℓ ^ 2 * iteratedDerivWithin 2 g (Icc 0 T) t) *
          TauCeti.W1p.intervalRepresentativeL hT uφ (projIcc 0 T hT.le t) := by
    rw [intervalIntegral.integral_of_le hT.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hfLp, huφ_val, ae_restrict_mem measurableSet_Ioo] with t hft hφt htI
    have hv : wkpScalarDerivL 0 T 1 0 uφ t = TauCeti.W1p.value uφ t := by
      rw [wkpScalarDerivL_zero_apply, TauCeti.Wkp.value_one]
    rw [hv, hft, hφt, RCLike.inner_apply, conj_trivial, hg'.2.1 t htI, mul_comm]
  rw [hterm1, hterm2, hrhs]
  have hi1 : IntervalIntegrable
      (fun t ↦ g t * TauCeti.W1p.intervalRepresentativeL hT uφ (projIcc 0 T hT.le t))
      volume 0 T :=
    (hg'.1.continuousOn.mul (((TauCeti.W1p.intervalRepresentativeL hT uφ).continuous.comp
      continuous_projIcc).continuousOn)).intervalIntegrable_of_Icc hT.le
  have hi2 : IntervalIntegrable
      (fun t ↦ iteratedDerivWithin 2 g (Icc 0 T) t *
        TauCeti.W1p.intervalRepresentativeL hT uφ (projIcc 0 T hT.le t)) volume 0 T :=
    ((hg'.1.continuousOn_iteratedDerivWithin le_rfl hs).mul
      (((TauCeti.W1p.intervalRepresentativeL hT uφ).continuous.comp
        continuous_projIcc).continuousOn)).intervalIntegrable_of_Icc hT.le
  have hrew : (fun t ↦ (g t - ℓ ^ 2 * iteratedDerivWithin 2 g (Icc 0 T) t) *
      TauCeti.W1p.intervalRepresentativeL hT uφ (projIcc 0 T hT.le t)) =
      fun t ↦ g t * TauCeti.W1p.intervalRepresentativeL hT uφ (projIcc 0 T hT.le t) -
        ℓ ^ 2 * (iteratedDerivWithin 2 g (Icc 0 T) t *
          TauCeti.W1p.intervalRepresentativeL hT uφ (projIcc 0 T hT.le t)) :=
    funext fun _ ↦ by ring
  rw [hrew, intervalIntegral.integral_sub hi1 (hi2.const_mul (ℓ ^ 2)),
    intervalIntegral.integral_const_mul]
  ring

/-! #### Fourier Sine Modes and Low-Pass Spectral Damping -/

/-- Fourier sine mode $\sin(k \pi t / T)$ on $[0, T]$. -/
def fourierSineMode (T : ℝ) (k : ℕ) (t : ℝ) : ℝ := Real.sin (k * Real.pi * t / T)

theorem fourierSineMode_def (T : ℝ) (k : ℕ) (t : ℝ) :
    fourierSineMode T k t = Real.sin (k * Real.pi * t / T) := by rfl

/-- Second-order Helmholtz low-pass spectral filter gain $(1 + \ell^2 w^2)^{-1}$. -/
def helmholtzFilterGain (ℓ w : ℝ) : ℝ := (1 + ℓ ^ 2 * w ^ 2)⁻¹

theorem helmholtzFilterGain_def (ℓ w : ℝ) :
    helmholtzFilterGain ℓ w = (1 + ℓ ^ 2 * w ^ 2)⁻¹ := by rfl

/-- The Helmholtz filter gain is strictly positive for all $\ell, w \in \mathbb{R}$. -/
theorem helmholtzFilterGain_pos (ℓ w : ℝ) : 0 < helmholtzFilterGain ℓ w := by
  rw [helmholtzFilterGain_def]; positivity

/-- The Helmholtz filter gain is at most $1$ for all $\ell, w \in \mathbb{R}$. -/
theorem helmholtzFilterGain_le_one (ℓ w : ℝ) : helmholtzFilterGain ℓ w ≤ 1 := by
  rw [helmholtzFilterGain_def]
  exact inv_le_one_of_one_le₀ (by linarith [mul_nonneg (sq_nonneg ℓ) (sq_nonneg w)])

/-- For nonzero $\ell$ and nonzero frequency $w$, the Helmholtz filter gain is strictly less
than $1$. -/
theorem helmholtzFilterGain_lt_one {ℓ w : ℝ} (hℓ : ℓ ≠ 0) (hw : w ≠ 0) :
    helmholtzFilterGain ℓ w < 1 := by
  rw [helmholtzFilterGain_def]
  exact inv_lt_one_of_one_lt₀ (by linarith [mul_pos (sq_pos_of_ne_zero hℓ) (sq_pos_of_ne_zero hw)])

/-- Modes with wavenumber above the cutoff ($\ell w > 1$) are damped below $1 / 2$. -/
theorem helmholtzFilterGain_lt_half {ℓ w : ℝ} (hcut : 1 < ℓ * w) :
    helmholtzFilterGain ℓ w < 1 / 2 := by
  rw [helmholtzFilterGain_def, one_div]
  refine (inv_lt_inv₀ (by positivity) zero_lt_two).2 ?_
  linarith [show 1 < (ℓ * w) ^ 2 by nlinarith, show (ℓ * w) ^ 2 = ℓ ^ 2 * w ^ 2 by ring]

/-- Strict spectral damping monotonicity in mode index $k$: for $T > 0$, $\ell > 0$, and
$k_1 < k_2$, higher Fourier modes experience strictly stronger damping. -/
theorem helmholtzFilterGain_strictAnti_mode {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    helmholtzFilterGain ℓ (k₂ * Real.pi / T) < helmholtzFilterGain ℓ (k₁ * Real.pi / T) := by
  rw [helmholtzFilterGain_def, helmholtzFilterGain_def]
  refine (inv_lt_inv₀ (by positivity) (by positivity)).2 ?_
  have hlt : (k₁ : ℝ) * Real.pi / T < (k₂ : ℝ) * Real.pi / T :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hk) Real.pi_pos) hT
  have hsq : ((k₁ : ℝ) * Real.pi / T) ^ 2 < ((k₂ : ℝ) * Real.pi / T) ^ 2 :=
    pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  linarith [mul_lt_mul_of_pos_left hsq (sq_pos_of_pos hℓ)]

/-- Exact Fourier sine eigenmode solution of `SolvesHelmholtzDirichletBVP`: for $T > 0$ and every
mode $k \in \mathbb{N}$, $g_k(t) = (1 + \ell^2 (k\pi/T)^2)^{-1} \sin(k\pi t / T)$ solves the
Dirichlet Helmholtz BVP with source $\sin(k\pi t / T)$. -/
theorem solvesHelmholtzDirichletBVP_fourierSineMode {T : ℝ} (hT : 0 < T) (ℓ : ℝ) (k : ℕ) :
    SolvesHelmholtzDirichletBVP T ℓ (fourierSineMode T k)
      (fun t ↦ helmholtzFilterGain ℓ (k * Real.pi / T) * fourierSineMode T k t) := by
  set w := (k : ℝ) * Real.pi / T
  set c := helmholtzFilterGain ℓ w
  have hmode : fourierSineMode T k = fun t ↦ Real.sin (w * t) :=
    funext fun t ↦ by rw [fourierSineMode_def]; congr 1; ring
  have hcd : ContDiff ℝ 2 (fun t ↦ c * fourierSineMode T k t) := by
    rw [hmode]; exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  rw [solvesHelmholtzDirichletBVP_def]
  refine ⟨hcd.contDiffOn, fun t ht ↦ ?_, by simp [fourierSineMode_def],
    by rw [fourierSineMode_def, mul_div_cancel_right₀ _ hT.ne', Real.sin_nat_mul_pi, mul_zero]⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT)
    hcd.contDiffAt (Ioo_subset_Icc_self ht)]
  have hd2 : iteratedDeriv 2 (fun s ↦ c * fourierSineMode T k s) t =
      -(c * w ^ 2 * fourierSineMode T k t) := by
    rw [hmode, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun s ↦ c * Real.sin (w * s)) = fun s ↦ (c * w) * Real.cos (w * s) :=
      funext fun s ↦ by simpa [mul_assoc] using ((hasDerivAt_sin_mul w s).const_mul c).deriv
    rw [hd1, ((hasDerivAt_cos_mul w t).const_mul (c * w)).deriv]; ring
  rw [hd2]
  have hc : c * (1 + ℓ ^ 2 * w ^ 2) = 1 := by
    dsimp only [c]; rw [helmholtzFilterGain_def]; exact inv_mul_cancel₀ (by positivity)
  linear_combination fourierSineMode T k t * hc

end HelmholtzBVP

end Papers.arxiv_2312_01929
