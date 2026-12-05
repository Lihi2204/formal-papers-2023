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
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Closure Control Space $\mathcal{S}$ and Fourth-Order Elliptic Riesz Boundary-Value Problems

This module builds on `Papers.arxiv-2312.01929.WeightedSobolev` to formalize the closure control
subspace $\mathcal{S} \subset C^3([0, 1])$ and the fourth-order elliptic Riesz boundary-value
problem on $[0, 1]$ used to extract $H^2(0, 1; \ell_1, \ell_2)$ Sobolev gradients and normal
elements in optimal turbulence closure problems (`arXiv:2312.01929v2`, Sections 2.2 and 3.3)
under standard Lean axioms:

1. Smooth closure control space $\mathcal{S}$ (`IsClosureControl`, `closureControlSubmodule`),
   containing constants and all cosine eigenmodes $\sigma \mapsto \cos(k\pi\sigma)$.
2. Specialized weighted Sobolev space `WeightedH2 ℓ₁ ℓ₂`, continuous representative extraction
   `weightedH2ContinuousRepCLM`, weak first-derivative extraction `weightedH2FirstDerivW1pCLM`,
   and the closed Neumann Hilbert subspace `WeightedH2Neumann ℓ₁ ℓ₂` characterized by
   $u'(0) = u'(1) = 0$.
3. Weak fourth-order Riesz representers (`fourthOrderRiesz`, `fourthOrderL2Riesz`), variational
   identities, and uniqueness.
4. Classical $C^4([0, 1])$ fourth-order elliptic Riesz BVP (`SolvesFourthOrderRieszBVP`) with
   vanishing first and third endpoint derivatives, integration by parts, uniqueness, weak-classical
   equivalence (`ofContDiffOnWeightedHp_eq_fourthOrderL2Riesz`), cosine eigenbasis solutions, and
   fourth-order spectral filter gain (`fourthOrderFilterGain`).

## Main declarations

* `IsClosureControl`, `closureControlSubmodule`, `const_mem_closureControlSubmodule`,
  `cosMode_mem_closureControlSubmodule`: closure control space $\mathcal{S}$.
* `WeightedH2`, `weightedH2ContinuousRepCLM`, `weightedH2FirstDerivW1pCLM`, `WeightedH2Neumann`,
  `fourthOrderRiesz`, `fourthOrderL2Riesz`, `fourthOrderL2Riesz_unique`: weak fourth-order Riesz
  representers.
* `SolvesFourthOrderRieszBVP`, `fourthOrderRiesz_ibp`, `SolvesFourthOrderRieszBVP.unique`,
  `ofContDiffOnWeightedHp_eq_fourthOrderL2Riesz`, `fourthOrderFilterGain`,
  `solvesFourthOrderRieszBVP_cosMode`: classical fourth-order Riesz BVP, weak-classical
  equivalence, and spectral damping.

## Source correspondence

* `mp23a_v14x.tex` (`arXiv:2312.01929v2`):
  Section 2.2 and Section 3.3.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_01929

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Matrix Topology

section FourthOrderBVP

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

private theorem hasDerivAt_sin_mul (w t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (w * s)) (w * Real.cos (w * t)) t := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sin (w * t)).comp t ((hasDerivAt_id t).const_mul w)

private theorem hasDerivAt_cos_mul (w t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (w * s)) (-(w * Real.sin (w * t))) t := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_cos (w * t)).comp t ((hasDerivAt_id t).const_mul w)

/-- Membership predicate for the closure control space $\mathcal{S}$:
$\varphi \in C^3([0, 1])$ with $\varphi'(0) = \varphi'(1) = 0$ and $\varphi^{(3)}(0) =
\varphi^{(3)}(1) = 0$. -/
def IsClosureControl (φ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 3 φ (Icc 0 1) ∧
    iteratedDerivWithin 1 φ (Icc 0 1) 0 = 0 ∧
    iteratedDerivWithin 1 φ (Icc 0 1) 1 = 0 ∧
    iteratedDerivWithin 3 φ (Icc 0 1) 0 = 0 ∧
    iteratedDerivWithin 3 φ (Icc 0 1) 1 = 0

theorem isClosureControl_def (φ : ℝ → ℝ) :
    IsClosureControl φ ↔
      ContDiffOn ℝ 3 φ (Icc 0 1) ∧
        iteratedDerivWithin 1 φ (Icc 0 1) 0 = 0 ∧
        iteratedDerivWithin 1 φ (Icc 0 1) 1 = 0 ∧
        iteratedDerivWithin 3 φ (Icc 0 1) 0 = 0 ∧
        iteratedDerivWithin 3 φ (Icc 0 1) 1 = 0 := by rfl

/-- Bundled linear subspace $\mathcal{S} \subset (\mathbb{R} \to \mathbb{R})$ of closure control
functions on $[0, 1]$ with vanishing first and third endpoint derivatives. -/
def closureControlSubmodule : Submodule ℝ (ℝ → ℝ) where
  carrier := {φ | IsClosureControl φ}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, isClosureControl_def]
    exact ⟨contDiffOn_const, by simp, by simp, by simp, by simp⟩
  add_mem' {φ ψ} hφ hψ := by
    rw [Set.mem_ofPred_eq, isClosureControl_def] at hφ hψ ⊢
    have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    refine ⟨hφ.1.add hψ.1, ?_, ?_, ?_, ?_⟩
    · rw [iteratedDerivWithin_add h0 hs ((hφ.1 0 h0).of_le (by norm_num))
        ((hψ.1 0 h0).of_le (by norm_num)), hφ.2.1, hψ.2.1, add_zero]
    · rw [iteratedDerivWithin_add h1 hs ((hφ.1 1 h1).of_le (by norm_num))
        ((hψ.1 1 h1).of_le (by norm_num)), hφ.2.2.1, hψ.2.2.1, add_zero]
    · rw [iteratedDerivWithin_add h0 hs (hφ.1 0 h0) (hψ.1 0 h0), hφ.2.2.2.1, hψ.2.2.2.1,
        add_zero]
    · rw [iteratedDerivWithin_add h1 hs (hφ.1 1 h1) (hψ.1 1 h1), hφ.2.2.2.2, hψ.2.2.2.2,
        add_zero]
  smul_mem' c {φ} hφ := by
    rw [Set.mem_ofPred_eq, isClosureControl_def] at hφ ⊢
    have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    refine ⟨contDiffOn_const.smul hφ.1, ?_, ?_, ?_, ?_⟩
    · rw [iteratedDerivWithin_const_smul h0 hs c ((hφ.1 0 h0).of_le (by norm_num)),
        hφ.2.1, smul_zero]
    · rw [iteratedDerivWithin_const_smul h1 hs c ((hφ.1 1 h1).of_le (by norm_num)),
        hφ.2.2.1, smul_zero]
    · rw [iteratedDerivWithin_const_smul h0 hs c (hφ.1 0 h0), hφ.2.2.2.1, smul_zero]
    · rw [iteratedDerivWithin_const_smul h1 hs c (hφ.1 1 h1), hφ.2.2.2.2, smul_zero]

@[simp, grind =]
theorem mem_closureControlSubmodule_iff (φ : ℝ → ℝ) :
    φ ∈ closureControlSubmodule ↔ IsClosureControl φ := by rfl

/-- Constant functions belong to `closureControlSubmodule`. -/
theorem const_mem_closureControlSubmodule (c : ℝ) :
    (fun _ ↦ c) ∈ closureControlSubmodule := by
  rw [mem_closureControlSubmodule_iff, isClosureControl_def]
  exact ⟨contDiffOn_const, by simp [iteratedDerivWithin_const],
    by simp [iteratedDerivWithin_const], by simp [iteratedDerivWithin_const],
    by simp [iteratedDerivWithin_const]⟩

/-- Cosine modes $\sigma \mapsto \cos(k\pi\sigma)$ belong to `closureControlSubmodule` for every
$k \in \mathbb{N}$. -/
theorem cosMode_mem_closureControlSubmodule (k : ℕ) :
    (fun σ : ℝ ↦ Real.cos (k * Real.pi * σ)) ∈ closureControlSubmodule := by
  set w : ℝ := k * Real.pi
  have hf : (fun σ : ℝ ↦ Real.cos (k * Real.pi * σ)) = fun σ ↦ Real.cos (w * σ) :=
    funext fun σ ↦ by ring
  have hcd : ContDiff ℝ 4 (fun σ ↦ Real.cos (w * σ)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hd1 : iteratedDeriv 1 (fun σ ↦ Real.cos (w * σ)) = fun σ ↦ -w * Real.sin (w * σ) :=
    funext fun σ ↦ by rw [iteratedDeriv_one, (hasDerivAt_cos_mul w σ).deriv]; ring
  have hd2 : iteratedDeriv 2 (fun σ ↦ Real.cos (w * σ)) = fun σ ↦ -(w ^ 2 * Real.cos (w * σ)) :=
    funext fun σ ↦ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, hd1]
      rw [((hasDerivAt_sin_mul w σ).const_mul (-w)).deriv]; ring
  have hd3 : iteratedDeriv 3 (fun σ ↦ Real.cos (w * σ)) = fun σ ↦ w ^ 3 * Real.sin (w * σ) :=
    funext fun σ ↦ by
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2]
      convert (((hasDerivAt_cos_mul w σ).const_mul (w ^ 2)).neg).deriv using 1; ring
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [mem_closureControlSubmodule_iff, isClosureControl_def, hf]
  refine ⟨hcd.contDiffOn.of_le (by norm_num), ?_, ?_, ?_, ?_⟩
  · rw [iteratedDerivWithin_eq_iteratedDeriv hs (hcd.contDiffAt.of_le (by norm_num)) h0, hd1]; simp
  · rw [iteratedDerivWithin_eq_iteratedDeriv hs (hcd.contDiffAt.of_le (by norm_num)) h1, hd1]
    simp [w, Real.sin_nat_mul_pi]
  · rw [iteratedDerivWithin_eq_iteratedDeriv hs (hcd.contDiffAt.of_le (by norm_num)) h0, hd3]; simp
  · rw [iteratedDerivWithin_eq_iteratedDeriv hs (hcd.contDiffAt.of_le (by norm_num)) h1, hd3]
    simp [w, Real.sin_nat_mul_pi]

/-- Positive length-scale `Fact` instance for `![1, ℓ₁, ℓ₂]` from `[Fact (0 < ℓ₁)]` and
`[Fact (0 < ℓ₂)]`. -/
scoped instance instFactPosScalesH2 {ℓ₁ ℓ₂ : ℝ} [h₁ : Fact (0 < ℓ₁)] [h₂ : Fact (0 < ℓ₂)] :
    Fact (∀ q : Fin (2 + 1), 0 < (![1, ℓ₁, ℓ₂] : Fin (2 + 1) → ℝ) q) :=
  ⟨Fin.forall_fin_succ.2 ⟨zero_lt_one, Fin.forall_fin_two.2 ⟨h₁.out, h₂.out⟩⟩⟩

/-- Specialized length-scale weighted Sobolev space $H^2(0, 1; \ell_1, \ell_2) :=
H^2(0, 1; (1, \ell_1, \ell_2))$. -/
abbrev WeightedH2 (ℓ₁ ℓ₂ : ℝ) : Type := WeightedHp 0 1 2 ![1, ℓ₁, ℓ₂]

/-- Explicit inner product formula on `WeightedH2 ℓ₁ ℓ₂`:
$\langle u, v \rangle_{H^2(0, 1; \ell_1, \ell_2)} = \langle u, v \rangle_{L^2(0, 1)} +
\ell_1^2 \langle u', v' \rangle_{L^2(0, 1)} + \ell_2^4 \langle u'', v'' \rangle_{L^2(0, 1)}$. -/
theorem WeightedH2.inner_eq {ℓ₁ ℓ₂ : ℝ}
    (u v : WeightedH2 ℓ₁ ℓ₂) :
    ⟪u, v⟫_ℝ =
      ⟪wkpScalarDerivL 0 1 2 0 u.toWkp, wkpScalarDerivL 0 1 2 0 v.toWkp⟫_ℝ +
        ℓ₁ ^ 2 * ⟪wkpScalarDerivL 0 1 2 1 u.toWkp, wkpScalarDerivL 0 1 2 1 v.toWkp⟫_ℝ +
        ℓ₂ ^ 4 * ⟪wkpScalarDerivL 0 1 2 2 u.toWkp, wkpScalarDerivL 0 1 2 2 v.toWkp⟫_ℝ := by
  rw [WeightedHp.inner_eq, Fin.sum_univ_three]
  have h0 : (![1, ℓ₁, ℓ₂] : Fin 3 → ℝ) 0 = 1 := rfl
  have h1 : (![1, ℓ₁, ℓ₂] : Fin 3 → ℝ) 1 = ℓ₁ := rfl
  have h2 : (![1, ℓ₁, ℓ₂] : Fin 3 → ℝ) 2 = ℓ₂ := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, h2, mul_zero, pow_zero, one_mul,
    mul_one]

/-- Continuous linear map extracting the unique continuous representative on $[0, 1]$ of an
element of `WeightedH2 ℓ₁ ℓ₂` ($\ell_1, \ell_2 > 0$). -/
def weightedH2ContinuousRepCLM (ℓ₁ ℓ₂ : ℝ) [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)] :
    WeightedH2 ℓ₁ ℓ₂ →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  ((TauCeti.W1p.intervalRepresentativeL (p := 2) (a := (0 : ℝ)) (b := 1) zero_lt_one).comp
    (TauCeti.Wkp.lowerOrderL 1)).comp
    (weightedHpToWkpCLE 0 1 2 ![1, ℓ₁, ℓ₂]).toContinuousLinearMap

/-- A.e. agreement on $(0, 1)$ between `weightedH2ContinuousRepCLM` and `TauCeti.Wkp.value 2`. -/
theorem weightedH2ContinuousRepCLM_ae {ℓ₁ ℓ₂ : ℝ} [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)]
    (u : WeightedH2 ℓ₁ ℓ₂) :
    (TauCeti.Wkp.value 2 u.toWkp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun σ ↦ weightedH2ContinuousRepCLM ℓ₁ ℓ₂ u (projIcc 0 1 zero_le_one σ) := by
  have hval := TauCeti.W1p.value_ae_eq_intervalRepresentativeL (p := 2) zero_lt_one
    (TauCeti.Wkp.lowerOrder 1 u.toWkp)
  rw [TauCeti.Wkp.value_lowerOrder_one] at hval
  refine hval.trans (Filter.Eventually.of_forall fun σ ↦ ?_)
  have heq : TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
      (TauCeti.Wkp.lowerOrder 1 u.toWkp) = weightedH2ContinuousRepCLM ℓ₁ ℓ₂ u := by
    change _ = (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one)
      (TauCeti.Wkp.lowerOrderL 1 ((weightedHpToWkpCLE 0 1 2 ![1, ℓ₁, ℓ₂]) u))
    rw [weightedHpToWkpCLE_apply, TauCeti.Wkp.lowerOrderL_apply]
  rw [heq]

private theorem exists_wkp_firstDeriv_of_wkp_two
    (u : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    ∃ d : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      TauCeti.W1p.value d = wkpScalarDerivL 0 1 2 1 u ∧
      TauCeti.W1p.gradient d = wkpScalarDerivL 0 1 2 2 u := by
  have hweak : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (wkpScalarDerivL 0 1 2 1 u)
      (fun x ↦ innerSL ℝ (wkpScalarDerivL 0 1 2 2 u x)) := by
    have hbase := TauCeti.Wkp.hasWeakLineDerivOn_gradient_lowerOrder u
    have hgrad : (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] wkpScalarDerivL 0 1 2 1 u := by
      have h1 : wkpScalarDerivL 0 1 2 1 u =
          TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) := by
        rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
          wkpScalarDerivL_succ_castSucc, wkpScalarDerivL_one_one_apply]
      exact h1 ▸ Filter.EventuallyEq.rfl
    have hhess : (fun x ↦ TauCeti.Wkp.iteratedGradient 1 u x 1) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] wkpScalarDerivL 0 1 2 2 u := by
      have h2 : wkpScalarDerivL 0 1 2 2 u =
          (evalOneIteratedGradientL 1).compLpL 2 (volume.restrict (Ioo (0 : ℝ) 1))
            (TauCeti.Wkp.iteratedGradient 1 u) := by
        rw [show (2 : Fin 3) = Fin.last 2 from rfl, wkpScalarDerivL_succ_last]
      rw [h2]
      filter_upwards [(evalOneIteratedGradientL 1).coeFn_compLpL (μ := volume.restrict (Ioo 0 1))
        (TauCeti.Wkp.iteratedGradient 1 u)] with x hx
      rw [hx, evalOneIteratedGradientL_succ, evalOneIteratedGradientL_zero]
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hline : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
        (wkpScalarDerivL 0 1 2 1 u) (wkpScalarDerivL 0 1 2 2 u) 1 :=
      (hbase.congr_ae hgrad).congr_ae_deriv hhess
    have hsmul := hline.smul_direction v
    rw [smul_eq_mul, mul_one] at hsmul
    refine hsmul.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Pi.smul_apply, smul_eq_mul]
  refine ⟨TauCeti.W1p.mk (wkpScalarDerivL 0 1 2 1 u) (wkpScalarDerivL 0 1 2 2 u) hweak,
    TauCeti.W1p.value_mk _ _ hweak, TauCeti.W1p.gradient_mk _ _ hweak⟩

/-- Continuous linear map sending $u \in H^2(0, 1; \ell_1, \ell_2)$ to its weak first derivative
$u' \in W^{1, 2}(0, 1)$. -/
def weightedH2FirstDerivW1pCLM (ℓ₁ ℓ₂ : ℝ) [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)] :
    WeightedH2 ℓ₁ ℓ₂ →L[ℝ] TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  let toLin : WeightedH2 ℓ₁ ℓ₂ →ₗ[ℝ] TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    { toFun := fun u ↦ (exists_wkp_firstDeriv_of_wkp_two u.toWkp).choose
      map_add' := fun u₁ u₂ ↦ by
        apply TauCeti.W1p.ext_value
        rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, map_add,
          TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
          (exists_wkp_firstDeriv_of_wkp_two (u₁ + u₂).toWkp).choose_spec.1,
          (exists_wkp_firstDeriv_of_wkp_two u₁.toWkp).choose_spec.1,
          (exists_wkp_firstDeriv_of_wkp_two u₂.toWkp).choose_spec.1,
          WeightedHp.toWkp_add, map_add]
      map_smul' := fun c u ↦ by
        apply TauCeti.W1p.ext_value
        rw [RingHom.id_apply, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, map_smul,
          TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
          (exists_wkp_firstDeriv_of_wkp_two (c • u).toWkp).choose_spec.1,
          (exists_wkp_firstDeriv_of_wkp_two u.toWkp).choose_spec.1,
          WeightedHp.toWkp_smul, map_smul] }
  toLin.mkContinuous (Real.sqrt (min (ℓ₁ ^ 2) (ℓ₂ ^ 4))⁻¹) fun u ↦ by
    have h1 : TauCeti.W1p.value (toLin u) = wkpScalarDerivL 0 1 2 1 u.toWkp :=
      (exists_wkp_firstDeriv_of_wkp_two u.toWkp).choose_spec.1
    have h2 : TauCeti.W1p.gradient (toLin u) = wkpScalarDerivL 0 1 2 2 u.toWkp :=
      (exists_wkp_firstDeriv_of_wkp_two u.toWkp).choose_spec.2
    set m := min (ℓ₁ ^ 2) (ℓ₂ ^ 4)
    have hm : 0 < m := lt_min (pow_pos Fact.out 2) (pow_pos Fact.out 4)
    have hsq : ‖toLin u‖ ^ 2 ≤ (Real.sqrt m⁻¹ * ‖u‖) ^ 2 := by
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, h1, h2, mul_pow,
        Real.sq_sqrt (inv_nonneg.2 hm.le)]
      have hnorm : m * (‖wkpScalarDerivL 0 1 2 1 u.toWkp‖ ^ 2 +
          ‖wkpScalarDerivL 0 1 2 2 u.toWkp‖ ^ 2) ≤ ‖u‖ ^ 2 := by
        rw [WeightedHp.norm_sq_eq, Fin.sum_univ_three]
        have h0' : (![1, ℓ₁, ℓ₂] : Fin 3 → ℝ) 0 = 1 := rfl
        have h1' : (![1, ℓ₁, ℓ₂] : Fin 3 → ℝ) 1 = ℓ₁ := rfl
        have h2' : (![1, ℓ₁, ℓ₂] : Fin 3 → ℝ) 2 = ℓ₂ := rfl
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h0', h1', h2', mul_zero, pow_zero,
          one_mul, mul_one]
        have hpow4 : ℓ₂ ^ (2 * 2) = ℓ₂ ^ 4 := by ring
        rw [hpow4]
        nlinarith [sq_nonneg ‖wkpScalarDerivL 0 1 2 0 u.toWkp‖,
          sq_nonneg ‖wkpScalarDerivL 0 1 2 1 u.toWkp‖,
          sq_nonneg ‖wkpScalarDerivL 0 1 2 2 u.toWkp‖,
          min_le_left (ℓ₁ ^ 2) (ℓ₂ ^ 4), min_le_right (ℓ₁ ^ 2) (ℓ₂ ^ 4)]
      exact (le_inv_mul_iff₀ hm).2 hnorm
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    exact hsq

@[simp↓, grind =]
theorem value_weightedH2FirstDerivW1pCLM {ℓ₁ ℓ₂ : ℝ} [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)]
    (u : WeightedH2 ℓ₁ ℓ₂) :
    TauCeti.W1p.value (weightedH2FirstDerivW1pCLM ℓ₁ ℓ₂ u) = wkpScalarDerivL 0 1 2 1 u.toWkp := by
  exact (exists_wkp_firstDeriv_of_wkp_two u.toWkp).choose_spec.1

@[simp↓, grind =]
theorem gradient_weightedH2FirstDerivW1pCLM {ℓ₁ ℓ₂ : ℝ} [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)]
    (u : WeightedH2 ℓ₁ ℓ₂) :
    TauCeti.W1p.gradient (weightedH2FirstDerivW1pCLM ℓ₁ ℓ₂ u) =
      wkpScalarDerivL 0 1 2 2 u.toWkp := by
  exact (exists_wkp_firstDeriv_of_wkp_two u.toWkp).choose_spec.2

/-- Closed Neumann subspace `WeightedH2Neumann ℓ₁ ℓ₂` $\subset H^2(0, 1; \ell_1, \ell_2)$
consisting of functions whose weak first derivative $u'$ lies in $H^1_0(0, 1)$ (so
$u'(0) = u'(1) = 0$). -/
def WeightedH2Neumann (ℓ₁ ℓ₂ : ℝ) [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)] :
    Submodule ℝ (WeightedH2 ℓ₁ ℓ₂) :=
  (TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2).toSubmodule.comap
    (weightedH2FirstDerivW1pCLM ℓ₁ ℓ₂).toLinearMap

@[simp, grind =]
theorem mem_weightedH2Neumann_iff {ℓ₁ ℓ₂ : ℝ} [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)]
    (u : WeightedH2 ℓ₁ ℓ₂) :
    u ∈ WeightedH2Neumann ℓ₁ ℓ₂ ↔
      weightedH2FirstDerivW1pCLM ℓ₁ ℓ₂ u ∈
        TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := by
  rfl

/-- Characterization of `WeightedH2Neumann ℓ₁ ℓ₂` by vanishing endpoint traces of the weak first
derivative $u'(0) = u'(1) = 0$. -/
theorem mem_weightedH2Neumann_iff_intervalTraceL_eq_zero {ℓ₁ ℓ₂ : ℝ}
    [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)] (u : WeightedH2 ℓ₁ ℓ₂) :
    u ∈ WeightedH2Neumann ℓ₁ ℓ₂ ↔
      TauCeti.W1p.intervalTraceL (a := (0 : ℝ)) (b := 1) zero_lt_one
        (weightedH2FirstDerivW1pCLM ℓ₁ ℓ₂ u) = 0 := by
  rw [mem_weightedH2Neumann_iff]
  exact TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by simp) zero_lt_one
    (weightedH2FirstDerivW1pCLM ℓ₁ ℓ₂ u)

/-- `WeightedH2Neumann ℓ₁ ℓ₂` is a closed subspace of `WeightedH2 ℓ₁ ℓ₂`. -/
theorem isClosed_weightedH2Neumann (ℓ₁ ℓ₂ : ℝ) [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)] :
    IsClosed (WeightedH2Neumann ℓ₁ ℓ₂ : Set (WeightedH2 ℓ₁ ℓ₂)) := by
  exact (TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2).isClosed.preimage
    (weightedH2FirstDerivW1pCLM ℓ₁ ℓ₂).continuous

/-- `WeightedH2Neumann ℓ₁ ℓ₂` is a complete Hilbert space. -/
instance instCompleteSpaceWeightedH2Neumann (ℓ₁ ℓ₂ : ℝ) [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)] :
    CompleteSpace (WeightedH2Neumann ℓ₁ ℓ₂) :=
  (isClosed_weightedH2Neumann ℓ₁ ℓ₂).completeSpace_coe

/-- Continuous linear $L^2(0, 1)$ value map on `WeightedH2 ℓ₁ ℓ₂`. -/
def weightedH2ValueCLM (ℓ₁ ℓ₂ : ℝ) [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)] :
    WeightedH2 ℓ₁ ℓ₂ →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (wkpScalarDerivL 0 1 2 0).comp (weightedHpToWkpCLE 0 1 2 ![1, ℓ₁, ℓ₂]).toContinuousLinearMap

@[simp, grind =]
theorem weightedH2ValueCLM_apply {ℓ₁ ℓ₂ : ℝ} [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)]
    (u : WeightedH2 ℓ₁ ℓ₂) :
    weightedH2ValueCLM ℓ₁ ℓ₂ u = wkpScalarDerivL 0 1 2 0 u.toWkp := by
  change (wkpScalarDerivL 0 1 2 0) ((weightedHpToWkpCLE 0 1 2 ![1, ℓ₁, ℓ₂]) u) = _
  rw [weightedHpToWkpCLE_apply]

/-- Weak fourth-order Riesz representer in `WeightedH2Neumann ℓ₁ ℓ₂` associated to an arbitrary
bounded linear functional on `WeightedH2Neumann ℓ₁ ℓ₂`. -/
def fourthOrderRiesz (ℓ₁ ℓ₂ : ℝ) [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)]
    (L : StrongDual ℝ (WeightedH2Neumann ℓ₁ ℓ₂)) : WeightedH2Neumann ℓ₁ ℓ₂ :=
  (InnerProductSpace.toDual ℝ (WeightedH2Neumann ℓ₁ ℓ₂)).symm L

@[simp↓, grind =]
theorem fourthOrderRiesz_inner {ℓ₁ ℓ₂ : ℝ} [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)]
    (L : StrongDual ℝ (WeightedH2Neumann ℓ₁ ℓ₂)) (φ' : WeightedH2Neumann ℓ₁ ℓ₂) :
    ⟪fourthOrderRiesz ℓ₁ ℓ₂ L, φ'⟫_ℝ = L φ' := by
  simp [fourthOrderRiesz]

/-- Weak fourth-order Riesz representer in `WeightedH2Neumann ℓ₁ ℓ₂` associated to an
$L^2(0, 1)$ source $f$. -/
def fourthOrderL2Riesz (ℓ₁ ℓ₂ : ℝ) [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)]
    (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) : WeightedH2Neumann ℓ₁ ℓ₂ :=
  fourthOrderRiesz ℓ₁ ℓ₂
    ((innerSL ℝ f).comp ((weightedH2ValueCLM ℓ₁ ℓ₂).comp (WeightedH2Neumann ℓ₁ ℓ₂).subtypeL))

@[simp↓, grind =]
theorem fourthOrderL2Riesz_inner {ℓ₁ ℓ₂ : ℝ} [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)]
    (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) (φ' : WeightedH2Neumann ℓ₁ ℓ₂) :
    ⟪fourthOrderL2Riesz ℓ₁ ℓ₂ f, φ'⟫_ℝ =
      ⟪f, wkpScalarDerivL 0 1 2 0 (φ' : WeightedH2 ℓ₁ ℓ₂).toWkp⟫_ℝ := by
  rw [fourthOrderL2Riesz, fourthOrderRiesz_inner]
  simp [weightedH2ValueCLM_apply]

/-- Uniqueness of the weak fourth-order Riesz representer `fourthOrderL2Riesz`. -/
theorem fourthOrderL2Riesz_unique {ℓ₁ ℓ₂ : ℝ} [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)]
    (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) {g : WeightedH2Neumann ℓ₁ ℓ₂}
    (hg : ∀ φ' : WeightedH2Neumann ℓ₁ ℓ₂,
      ⟪g, φ'⟫_ℝ = ⟪f, wkpScalarDerivL 0 1 2 0 (φ' : WeightedH2 ℓ₁ ℓ₂).toWkp⟫_ℝ) :
    g = fourthOrderL2Riesz ℓ₁ ℓ₂ f :=
  ext_inner_right ℝ fun φ' ↦ (hg φ').trans (fourthOrderL2Riesz_inner f φ').symm

/-! #### Classical $C^4([0, 1])$ Fourth-Order Riesz BVP -/

/-- Classical $C^4([0, 1])$ fourth-order elliptic Riesz boundary-value problem:
$(1 - \ell_1^2 d^2/d\sigma^2 + \ell_2^4 d^4/d\sigma^4) g = f$ on $(0, 1)$ with
$g^{(1)}(0) = g^{(1)}(1) = g^{(3)}(0) = g^{(3)}(1) = 0$. -/
def SolvesFourthOrderRieszBVP (ℓ₁ ℓ₂ : ℝ) (f g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 4 g (Icc 0 1) ∧
    (∀ σ ∈ Ioo (0 : ℝ) 1,
      g σ - ℓ₁ ^ 2 * iteratedDerivWithin 2 g (Icc 0 1) σ +
        ℓ₂ ^ 4 * iteratedDerivWithin 4 g (Icc 0 1) σ = f σ) ∧
    iteratedDerivWithin 1 g (Icc 0 1) 0 = 0 ∧
    iteratedDerivWithin 1 g (Icc 0 1) 1 = 0 ∧
    iteratedDerivWithin 3 g (Icc 0 1) 0 = 0 ∧
    iteratedDerivWithin 3 g (Icc 0 1) 1 = 0

theorem solvesFourthOrderRieszBVP_def (ℓ₁ ℓ₂ : ℝ) (f g : ℝ → ℝ) :
    SolvesFourthOrderRieszBVP ℓ₁ ℓ₂ f g ↔
      ContDiffOn ℝ 4 g (Icc 0 1) ∧
        (∀ σ ∈ Ioo (0 : ℝ) 1,
          g σ - ℓ₁ ^ 2 * iteratedDerivWithin 2 g (Icc 0 1) σ +
            ℓ₂ ^ 4 * iteratedDerivWithin 4 g (Icc 0 1) σ = f σ) ∧
        iteratedDerivWithin 1 g (Icc 0 1) 0 = 0 ∧
        iteratedDerivWithin 1 g (Icc 0 1) 1 = 0 ∧
        iteratedDerivWithin 3 g (Icc 0 1) 0 = 0 ∧
        iteratedDerivWithin 3 g (Icc 0 1) 1 = 0 := by rfl

/-- Smoothness projection from `SolvesFourthOrderRieszBVP`. -/
theorem SolvesFourthOrderRieszBVP.contDiffOn {ℓ₁ ℓ₂ : ℝ} {f g : ℝ → ℝ}
    (hg : SolvesFourthOrderRieszBVP ℓ₁ ℓ₂ f g) : ContDiffOn ℝ 4 g (Icc 0 1) := by
  rw [solvesFourthOrderRieszBVP_def] at hg; exact hg.1

/-- Any classical solution to `SolvesFourthOrderRieszBVP` lies in `closureControlSubmodule`. -/
theorem SolvesFourthOrderRieszBVP.mem_closureControlSubmodule {ℓ₁ ℓ₂ : ℝ} {f g : ℝ → ℝ}
    (hg : SolvesFourthOrderRieszBVP ℓ₁ ℓ₂ f g) : g ∈ closureControlSubmodule := by
  rw [solvesFourthOrderRieszBVP_def] at hg
  rw [mem_closureControlSubmodule_iff, isClosureControl_def]
  exact ⟨hg.1.of_le (by norm_num), hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2⟩

/-- Every element $\varphi \in C^2([0, 1])$ with $\varphi'(0) = \varphi'(1) = 0$ (and hence every
element of $\mathcal{S}$) embeds into `WeightedH2Neumann ℓ₁ ℓ₂`. -/
theorem ofContDiffOnWeightedHp_mem_weightedH2Neumann {ℓ₁ ℓ₂ : ℝ} [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)]
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Icc 0 1))
    (h0 : iteratedDerivWithin 1 φ (Icc 0 1) 0 = 0)
    (h1 : iteratedDerivWithin 1 φ (Icc 0 1) 1 = 0) :
    ofContDiffOnWeightedHp (a := (0 : ℝ)) (b := 1) zero_lt_one ![1, ℓ₁, ℓ₂] φ hφ ∈
      WeightedH2Neumann ℓ₁ ℓ₂ := by
  rw [mem_weightedH2Neumann_iff_intervalTraceL_eq_zero]
  set u := ofContDiffOnWeightedHp (a := (0 : ℝ)) (b := 1) zero_lt_one ![1, ℓ₁, ℓ₂] φ hφ
  have hcont : Continuous fun σ : Icc (0 : ℝ) 1 ↦ iteratedDerivWithin 1 φ (Icc 0 1) σ.1 :=
    (hφ.continuousOn_iteratedDerivWithin (by norm_num)
      (uniqueDiffOn_Icc zero_lt_one)).domRestrict
  let φ'Map : C(Icc (0 : ℝ) 1, ℝ) := ⟨_, hcont⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL (p := 2) (a := (0 : ℝ)) (b := 1) zero_lt_one
      (weightedH2FirstDerivW1pCLM ℓ₁ ℓ₂ u) = φ'Map := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, value_weightedH2FirstDerivW1pCLM]
    have hae := wkpScalarDerivL_ofContDiffOnWeightedHp_ae (a := (0 : ℝ)) (b := 1) (p := 2)
      zero_lt_one ![1, ℓ₁, ℓ₂] φ hφ 1
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with σ hσ hσI
    rw [hσ, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hσI)]; rfl
  rw [TauCeti.W1p.intervalTraceL_apply, hrep]
  exact Prod.ext h0 h1

/-- Classical integration by parts for a solution of `SolvesFourthOrderRieszBVP` against any
$C^2([0, 1])$ perturbation $\phi'$ with vanishing first endpoint derivatives $\phi'(0)$ and
$\phi'(1)$ (in particular any $\phi' \in \mathcal{S}$). -/
theorem fourthOrderRiesz_ibp {ℓ₁ ℓ₂ : ℝ} {f g φ' : ℝ → ℝ}
    (hg : SolvesFourthOrderRieszBVP ℓ₁ ℓ₂ f g) (hφ : ContDiffOn ℝ 2 φ' (Icc 0 1))
    (hφ1_0 : iteratedDerivWithin 1 φ' (Icc 0 1) 0 = 0)
    (hφ1_1 : iteratedDerivWithin 1 φ' (Icc 0 1) 1 = 0) :
    ∫ σ in (0 : ℝ)..1, f σ * φ' σ =
      (∫ σ in (0 : ℝ)..1, g σ * φ' σ) +
        ℓ₁ ^ 2 * (∫ σ in (0 : ℝ)..1,
          iteratedDerivWithin 1 g (Icc 0 1) σ * iteratedDerivWithin 1 φ' (Icc 0 1) σ) +
        ℓ₂ ^ 4 * (∫ σ in (0 : ℝ)..1,
          iteratedDerivWithin 2 g (Icc 0 1) σ * iteratedDerivWithin 2 φ' (Icc 0 1) σ) := by
  rw [solvesFourthOrderRieszBVP_def] at hg
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hae : ∫ σ in (0 : ℝ)..1, f σ * φ' σ =
      ∫ σ in (0 : ℝ)..1, (g σ - ℓ₁ ^ 2 * iteratedDerivWithin 2 g (Icc 0 1) σ +
        ℓ₂ ^ 4 * iteratedDerivWithin 4 g (Icc 0 1) σ) * φ' σ := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ using by rw [hg.2.1 σ hσ]
  rw [hae]
  have hi0 : IntervalIntegrable (fun σ ↦ g σ * φ' σ) volume 0 1 :=
    (hg.1.continuousOn.mul hφ.continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun σ ↦ iteratedDerivWithin 2 g (Icc 0 1) σ * φ' σ) volume 0 1 :=
    ((hg.1.continuousOn_iteratedDerivWithin (by norm_num) hs).mul
      hφ.continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hi4 : IntervalIntegrable (fun σ ↦ iteratedDerivWithin 4 g (Icc 0 1) σ * φ' σ) volume 0 1 :=
    ((hg.1.continuousOn_iteratedDerivWithin le_rfl hs).mul
      hφ.continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hrew : (fun σ ↦ (g σ - ℓ₁ ^ 2 * iteratedDerivWithin 2 g (Icc 0 1) σ +
      ℓ₂ ^ 4 * iteratedDerivWithin 4 g (Icc 0 1) σ) * φ' σ) =
      fun σ ↦ g σ * φ' σ - ℓ₁ ^ 2 * (iteratedDerivWithin 2 g (Icc 0 1) σ * φ' σ) +
        ℓ₂ ^ 4 * (iteratedDerivWithin 4 g (Icc 0 1) σ * φ' σ) :=
    funext fun _ ↦ by ring
  rw [hrew, intervalIntegral.integral_add (hi0.sub (hi2.const_mul (ℓ₁ ^ 2)))
      (hi4.const_mul (ℓ₂ ^ 4)),
    intervalIntegral.integral_sub hi0 (hi2.const_mul (ℓ₁ ^ 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hibp2 := ibp_iteratedDerivWithin zero_lt_one (j := 1) (k := 0)
    (hg.1.of_le (by norm_num)) (hφ.of_le (by norm_num))
  have hibp4 := ibp_iteratedDerivWithin zero_lt_one (j := 3) (k := 0)
    hg.1 (hφ.of_le (by norm_num))
  have hibp3 := ibp_iteratedDerivWithin zero_lt_one (j := 2) (k := 1)
    (hg.1.of_le (by norm_num)) hφ
  simp only [Nat.reduceAdd, iteratedDerivWithin_zero] at hibp2 hibp4 hibp3
  rw [hibp2, hibp4, hibp3, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2, hφ1_0, hφ1_1]
  ring

/-- Classical uniqueness on $[0, 1]$ for `SolvesFourthOrderRieszBVP`. -/
theorem SolvesFourthOrderRieszBVP.unique {ℓ₁ ℓ₂ : ℝ} {f g₁ g₂ : ℝ → ℝ}
    (hg₁ : SolvesFourthOrderRieszBVP ℓ₁ ℓ₂ f g₁)
    (hg₂ : SolvesFourthOrderRieszBVP ℓ₁ ℓ₂ f g₂) :
    EqOn g₁ g₂ (Icc 0 1) := by
  rw [solvesFourthOrderRieszBVP_def] at hg₁ hg₂
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hd : SolvesFourthOrderRieszBVP ℓ₁ ℓ₂ (fun _ ↦ 0) (g₁ - g₂) := by
    rw [solvesFourthOrderRieszBVP_def]
    refine ⟨hg₁.1.sub hg₂.1, fun σ hσ ↦ ?_, ?_, ?_, ?_, ?_⟩
    · have h2 := iteratedDerivWithin_sub (n := 2) (Ioo_subset_Icc_self hσ) hs
        ((hg₁.1 σ (Ioo_subset_Icc_self hσ)).of_le (by norm_num))
        ((hg₂.1 σ (Ioo_subset_Icc_self hσ)).of_le (by norm_num))
      have h4 := iteratedDerivWithin_sub (n := 4) (Ioo_subset_Icc_self hσ) hs
        (hg₁.1 σ (Ioo_subset_Icc_self hσ)) (hg₂.1 σ (Ioo_subset_Icc_self hσ))
      simp only [Pi.sub_apply] at h2 h4 ⊢; rw [h2, h4]; linarith [hg₁.2.1 σ hσ, hg₂.2.1 σ hσ]
    · simpa [hg₁.2.2.1, hg₂.2.2.1] using iteratedDerivWithin_sub (n := 1) h0 hs
        ((hg₁.1 0 h0).of_le (by norm_num)) ((hg₂.1 0 h0).of_le (by norm_num))
    · simpa [hg₁.2.2.2.1, hg₂.2.2.2.1] using iteratedDerivWithin_sub (n := 1) h1 hs
        ((hg₁.1 1 h1).of_le (by norm_num)) ((hg₂.1 1 h1).of_le (by norm_num))
    · simpa [hg₁.2.2.2.2.1, hg₂.2.2.2.2.1] using iteratedDerivWithin_sub (n := 3) h0 hs
        ((hg₁.1 0 h0).of_le (by norm_num)) ((hg₂.1 0 h0).of_le (by norm_num))
    · simpa [hg₁.2.2.2.2.2, hg₂.2.2.2.2.2] using iteratedDerivWithin_sub (n := 3) h1 hs
        ((hg₁.1 1 h1).of_le (by norm_num)) ((hg₂.1 1 h1).of_le (by norm_num))
  have hibp := fourthOrderRiesz_ibp hd ((hg₁.1.sub hg₂.1).of_le (by norm_num))
    (by rw [solvesFourthOrderRieszBVP_def] at hd; exact hd.2.2.1)
    (by rw [solvesFourthOrderRieszBVP_def] at hd; exact hd.2.2.2.1)
  simp only [zero_mul, intervalIntegral.integral_zero] at hibp
  have hsq0 : (∫ σ in (0 : ℝ)..1, (g₁ - g₂) σ * (g₁ σ - g₂ σ)) =
      ∫ σ in (0 : ℝ)..1, (g₁ - g₂) σ ^ 2 :=
    intervalIntegral.integral_congr fun _ _ ↦ by simp [sq]
  have hsq1 : (∫ σ in (0 : ℝ)..1,
      iteratedDerivWithin 1 (g₁ - g₂) (Icc 0 1) σ *
        iteratedDerivWithin 1 (fun x ↦ g₁ x - g₂ x) (Icc 0 1) σ) =
      ∫ σ in (0 : ℝ)..1, iteratedDerivWithin 1 (g₁ - g₂) (Icc 0 1) σ ^ 2 :=
    intervalIntegral.integral_congr fun _ _ ↦ by simp [sq, Pi.sub_def]
  have hsq2 : (∫ σ in (0 : ℝ)..1,
      iteratedDerivWithin 2 (g₁ - g₂) (Icc 0 1) σ *
        iteratedDerivWithin 2 (fun x ↦ g₁ x - g₂ x) (Icc 0 1) σ) =
      ∫ σ in (0 : ℝ)..1, iteratedDerivWithin 2 (g₁ - g₂) (Icc 0 1) σ ^ 2 :=
    intervalIntegral.integral_congr fun _ _ ↦ by simp [sq, Pi.sub_def]
  rw [hsq0, hsq1, hsq2] at hibp
  have hn0 : 0 ≤ ∫ σ in (0 : ℝ)..1, (g₁ - g₂) σ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hn1 : 0 ≤ ℓ₁ ^ 2 * ∫ σ in (0 : ℝ)..1, iteratedDerivWithin 1 (g₁ - g₂) (Icc 0 1) σ ^ 2 :=
    mul_nonneg (sq_nonneg ℓ₁) (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
  have hn2 : 0 ≤ ℓ₂ ^ 4 * ∫ σ in (0 : ℝ)..1, iteratedDerivWithin 2 (g₁ - g₂) (Icc 0 1) σ ^ 2 :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
  have h0_int : ∫ σ in (0 : ℝ)..1, (g₁ - g₂) σ ^ 2 = 0 := by linarith
  have heq := eqOn_Icc_of_integral_sq_eq_zero zero_lt_one (hg₁.1.sub hg₂.1).continuousOn h0_int
  exact fun σ hσ ↦ sub_eq_zero.1 (heq σ hσ)

/-- Every classical solution of `SolvesFourthOrderRieszBVP` embeds into `WeightedH2Neumann ℓ₁ ℓ₂`
as the exact weak Riesz representer `fourthOrderL2Riesz`. -/
theorem ofContDiffOnWeightedHp_eq_fourthOrderL2Riesz {ℓ₁ ℓ₂ : ℝ} [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)]
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : SolvesFourthOrderRieszBVP ℓ₁ ℓ₂ f g) :
    ∃ hgN : ofContDiffOnWeightedHp (a := (0 : ℝ)) (b := 1) zero_lt_one ![1, ℓ₁, ℓ₂] g
        (hg.contDiffOn.of_le (by norm_num)) ∈ WeightedH2Neumann ℓ₁ ℓ₂,
      (⟨ofContDiffOnWeightedHp (a := (0 : ℝ)) (b := 1) zero_lt_one ![1, ℓ₁, ℓ₂] g
          (hg.contDiffOn.of_le (by norm_num)), hgN⟩ : WeightedH2Neumann ℓ₁ ℓ₂) =
        fourthOrderL2Riesz ℓ₁ ℓ₂ ((memLp_two_of_continuousOn_Icc hf).toLp f) := by
  have hg' := hg; rw [solvesFourthOrderRieszBVP_def] at hg'
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hgN : ofContDiffOnWeightedHp (a := (0 : ℝ)) (b := 1) zero_lt_one ![1, ℓ₁, ℓ₂] g
      (hg.contDiffOn.of_le (by norm_num)) ∈ WeightedH2Neumann ℓ₁ ℓ₂ :=
    ofContDiffOnWeightedHp_mem_weightedH2Neumann (hg.contDiffOn.of_le (by norm_num))
      hg'.2.2.1 hg'.2.2.2.1
  refine ⟨hgN, fourthOrderL2Riesz_unique _ fun φ' ↦ ?_⟩
  set gH2 : WeightedH2 ℓ₁ ℓ₂ := ofContDiffOnWeightedHp (a := (0 : ℝ)) (b := 1) zero_lt_one
    ![1, ℓ₁, ℓ₂] g (hg.contDiffOn.of_le (by norm_num))
  set uφ : WeightedH2 ℓ₁ ℓ₂ := φ'.1
  set v₀ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := TauCeti.Wkp.lowerOrder 1 uφ.toWkp
  set v₁ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := weightedH2FirstDerivW1pCLM ℓ₁ ℓ₂ uφ
  have hv₁_trace : TauCeti.W1p.intervalTraceL zero_lt_one v₁ = 0 :=
    (mem_weightedH2Neumann_iff_intervalTraceL_eq_zero uφ).1 φ'.2
  have hg1_cd : ContDiffOn ℝ 1 (iteratedDerivWithin 1 g (Icc 0 1)) (Icc 0 1) :=
    ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hs).1
      (hg'.1.of_le (by norm_num : (2 : ℕ∞ω) ≤ 4))).2
  have hg2_cd : ContDiffOn ℝ 1 (iteratedDerivWithin 2 g (Icc 0 1)) (Icc 0 1) :=
    ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hs).1
      (hg'.1.of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))).2
  have hg3_cd : ContDiffOn ℝ 1 (iteratedDerivWithin 3 g (Icc 0 1)) (Icc 0 1) :=
    ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hs).1 hg'.1).2
  set g1W1 : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    (ofContDiffOnWeightedHp (p := 1) zero_lt_one ![1, 1] _ hg1_cd).toWkp
  set g2W1 : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    (ofContDiffOnWeightedHp (p := 1) zero_lt_one ![1, 1] _ hg2_cd).toWkp
  set g3W1 : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    (ofContDiffOnWeightedHp (p := 1) zero_lt_one ![1, 1] _ hg3_cd).toWkp
  have hrep1 : TauCeti.W1p.intervalRepresentativeL zero_lt_one g1W1 =
      ⟨fun σ ↦ iteratedDerivWithin 1 g (Icc 0 1) σ.1, hg1_cd.continuousOn.domRestrict⟩ := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    have hv := value_ofContDiffOnWeightedHp_ae (p := 1) zero_lt_one ![1, 1] _ hg1_cd
    rw [TauCeti.Wkp.value_one] at hv
    filter_upwards [hv, ae_restrict_mem measurableSet_Ioo] with σ hσ hσI
    rw [hσ, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hσI)]; rfl
  have hrep2 : TauCeti.W1p.intervalRepresentativeL zero_lt_one g2W1 =
      ⟨fun σ ↦ iteratedDerivWithin 2 g (Icc 0 1) σ.1, hg2_cd.continuousOn.domRestrict⟩ := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    have hv := value_ofContDiffOnWeightedHp_ae (p := 1) zero_lt_one ![1, 1] _ hg2_cd
    rw [TauCeti.Wkp.value_one] at hv
    filter_upwards [hv, ae_restrict_mem measurableSet_Ioo] with σ hσ hσI
    rw [hσ, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hσI)]; rfl
  have hrep3 : TauCeti.W1p.intervalRepresentativeL zero_lt_one g3W1 =
      ⟨fun σ ↦ iteratedDerivWithin 3 g (Icc 0 1) σ.1, hg3_cd.continuousOn.domRestrict⟩ := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    have hv := value_ofContDiffOnWeightedHp_ae (p := 1) zero_lt_one ![1, 1] _ hg3_cd
    rw [TauCeti.Wkp.value_one] at hv
    filter_upwards [hv, ae_restrict_mem measurableSet_Ioo] with σ hσ hσI
    rw [hσ, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hσI)]; rfl
  have hg1_tr : TauCeti.W1p.intervalTraceL zero_lt_one g1W1 = 0 := by
    rw [TauCeti.W1p.intervalTraceL_apply, hrep1]; exact Prod.ext hg'.2.2.1 hg'.2.2.2.1
  have hg3_tr : TauCeti.W1p.intervalTraceL zero_lt_one g3W1 = 0 := by
    rw [TauCeti.W1p.intervalTraceL_apply, hrep3]; exact Prod.ext hg'.2.2.2.2.1 hg'.2.2.2.2.2
  have hibp_1 := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub
    zero_lt_one g1W1 v₀
  have hibp_2 := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub
    zero_lt_one g2W1 v₁
  have hibp_3 := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub
    zero_lt_one g3W1 v₀
  rw [hg1_tr] at hibp_1
  rw [hv₁_trace] at hibp_2
  rw [hg3_tr] at hibp_3
  simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, mul_zero, sub_self, zero_sub]
    at hibp_1 hibp_2 hibp_3
  set φRep : ℝ → ℝ := fun σ ↦
    TauCeti.W1p.intervalRepresentativeL zero_lt_one v₀ (projIcc 0 1 zero_le_one σ)
  have hφRep_cont : ContinuousOn φRep (Icc 0 1) :=
    ((TauCeti.W1p.intervalRepresentativeL zero_lt_one v₀).continuous.comp
      continuous_projIcc).continuousOn
  have hv₀_val := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v₀
  have hv₁_val := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v₁
  have hd0_uφ : ∀ σ, wkpScalarDerivL 0 1 2 0 uφ.toWkp σ = TauCeti.W1p.value v₀ σ := fun σ ↦ by
    rw [wkpScalarDerivL_zero_apply, TauCeti.Wkp.value_lowerOrder_one]
  have hd1_uφ : wkpScalarDerivL 0 1 2 1 uφ.toWkp = TauCeti.W1p.gradient v₀ := by
    rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
      wkpScalarDerivL_succ_castSucc, wkpScalarDerivL_one_one_apply]
  have hd2_uφ : wkpScalarDerivL 0 1 2 2 uφ.toWkp = TauCeti.W1p.gradient v₁ :=
    (gradient_weightedH2FirstDerivW1pCLM uφ).symm
  have hg_ae0 := wkpScalarDerivL_ofContDiffOnWeightedHp_ae (p := 2) zero_lt_one ![1, ℓ₁, ℓ₂] g
    (hg.contDiffOn.of_le (by norm_num)) 0
  have hg_ae1 := wkpScalarDerivL_ofContDiffOnWeightedHp_ae (p := 2) zero_lt_one ![1, ℓ₁, ℓ₂] g
    (hg.contDiffOn.of_le (by norm_num)) 1
  have hg_ae2 := wkpScalarDerivL_ofContDiffOnWeightedHp_ae (p := 2) zero_lt_one ![1, ℓ₁, ℓ₂] g
    (hg.contDiffOn.of_le (by norm_num)) 2
  have hg1_grad_ae := wkpScalarDerivL_ofContDiffOnWeightedHp_ae (p := 1) zero_lt_one ![1, 1] _
    hg1_cd 1
  have hg2_grad_ae := wkpScalarDerivL_ofContDiffOnWeightedHp_ae (p := 1) zero_lt_one ![1, 1] _
    hg2_cd 1
  have hg3_grad_ae := wkpScalarDerivL_ofContDiffOnWeightedHp_ae (p := 1) zero_lt_one ![1, 1] _
    hg3_cd 1
  change ⟪gH2, uφ⟫_ℝ = _
  rw [WeightedH2.inner_eq, L2.inner_def, L2.inner_def, L2.inner_def, L2.inner_def]
  have ht0 : ∫ σ, ⟪wkpScalarDerivL 0 1 2 0 gH2.toWkp σ, wkpScalarDerivL 0 1 2 0 uφ.toWkp σ⟫_ℝ
      ∂volume.restrict (Ioo 0 1) = ∫ σ in (0 : ℝ)..1, g σ * φRep σ := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hg_ae0, hv₀_val] with σ hgσ hvσ
    rw [hd0_uφ σ, hgσ, hvσ]
    simp only [Fin.val_zero, iteratedDerivWithin_zero, RCLike.inner_apply, conj_trivial]
    exact mul_comm _ _
  have ht1 : ∫ σ, ⟪wkpScalarDerivL 0 1 2 1 gH2.toWkp σ, wkpScalarDerivL 0 1 2 1 uφ.toWkp σ⟫_ℝ
      ∂volume.restrict (Ioo 0 1) =
      -∫ σ in (0 : ℝ)..1, iteratedDerivWithin 2 g (Icc 0 1) σ * φRep σ := by
    have hl : ∫ σ, ⟪wkpScalarDerivL 0 1 2 1 gH2.toWkp σ, wkpScalarDerivL 0 1 2 1 uφ.toWkp σ⟫_ℝ
        ∂volume.restrict (Ioo 0 1) =
        ∫ σ in (0 : ℝ)..1,
          TauCeti.W1p.intervalRepresentativeL zero_lt_one g1W1 (projIcc 0 1 zero_le_one σ) *
            TauCeti.W1p.gradient v₀ σ := by
      rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hg_ae1, ae_restrict_mem measurableSet_Ioo] with σ hgσ hσI
      rw [hd1_uφ, hgσ, hrep1, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hσI)]
      simp only [RCLike.inner_apply, conj_trivial]
      exact mul_comm _ _
    rw [hl, hibp_1, neg_inj, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hg1_grad_ae] with σ hgσ
    rw [wkpScalarDerivL_one_one_apply] at hgσ
    rw [hgσ]
    simp only [Fin.val_one]
    rw [iteratedDerivWithin_one, ← iteratedDerivWithin_succ]
  have ht2 : ∫ σ, ⟪wkpScalarDerivL 0 1 2 2 gH2.toWkp σ, wkpScalarDerivL 0 1 2 2 uφ.toWkp σ⟫_ℝ
      ∂volume.restrict (Ioo 0 1) =
      ∫ σ in (0 : ℝ)..1, iteratedDerivWithin 4 g (Icc 0 1) σ * φRep σ := by
    have hl : ∫ σ, ⟪wkpScalarDerivL 0 1 2 2 gH2.toWkp σ, wkpScalarDerivL 0 1 2 2 uφ.toWkp σ⟫_ℝ
        ∂volume.restrict (Ioo 0 1) =
        ∫ σ in (0 : ℝ)..1,
          TauCeti.W1p.intervalRepresentativeL zero_lt_one g2W1 (projIcc 0 1 zero_le_one σ) *
            TauCeti.W1p.gradient v₁ σ := by
      rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hg_ae2, ae_restrict_mem measurableSet_Ioo] with σ hgσ hσI
      rw [hd2_uφ, hgσ, hrep2, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hσI)]
      simp only [RCLike.inner_apply, conj_trivial]
      exact mul_comm _ _
    have hm : ∫ σ in (0 : ℝ)..1,
        TauCeti.W1p.gradient g2W1 σ *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one v₁ (projIcc 0 1 zero_le_one σ) =
        ∫ σ in (0 : ℝ)..1,
          TauCeti.W1p.intervalRepresentativeL zero_lt_one g3W1 (projIcc 0 1 zero_le_one σ) *
            TauCeti.W1p.gradient v₀ σ := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hg2_grad_ae, hv₁_val, ae_restrict_mem measurableSet_Ioo] with σ hgσ hvσ hσI
      rw [wkpScalarDerivL_one_one_apply] at hgσ
      simp only [Fin.val_one, iteratedDerivWithin_one] at hgσ
      have hv1_grad : TauCeti.W1p.value v₁ σ = TauCeti.W1p.gradient v₀ σ := by
        rw [value_weightedH2FirstDerivW1pCLM, hd1_uφ]
      rw [hgσ, ← iteratedDerivWithin_succ, ← hvσ, hv1_grad, hrep3,
        projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hσI)]
      rfl
    rw [hl, hibp_2, hm, hibp_3, neg_neg, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hg3_grad_ae] with σ hgσ
    rw [wkpScalarDerivL_one_one_apply] at hgσ
    simp only [Fin.val_one, iteratedDerivWithin_one] at hgσ
    rw [hgσ, ← iteratedDerivWithin_succ]
  have hrhs : ∫ σ,
      ⟪((memLp_two_of_continuousOn_Icc hf).toLp f) σ, wkpScalarDerivL 0 1 2 0 uφ.toWkp σ⟫_ℝ
      ∂volume.restrict (Ioo 0 1) =
      ∫ σ in (0 : ℝ)..1,
        (g σ - ℓ₁ ^ 2 * iteratedDerivWithin 2 g (Icc 0 1) σ +
          ℓ₂ ^ 4 * iteratedDerivWithin 4 g (Icc 0 1) σ) * φRep σ := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_of_continuousOn_Icc hf).coeFn_toLp, hv₀_val,
      ae_restrict_mem measurableSet_Ioo] with σ hfσ hvσ hσI
    rw [hd0_uφ σ, hfσ, hvσ, RCLike.inner_apply, conj_trivial, hg'.2.1 σ hσI, mul_comm]
  rw [ht0, ht1, ht2, hrhs]
  have hi0 : IntervalIntegrable (fun σ ↦ g σ * φRep σ) volume 0 1 :=
    (hg'.1.continuousOn.mul hφRep_cont).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun σ ↦ iteratedDerivWithin 2 g (Icc 0 1) σ * φRep σ) volume 0 1 :=
    ((hg'.1.continuousOn_iteratedDerivWithin (by norm_num) hs).mul
      hφRep_cont).intervalIntegrable_of_Icc zero_le_one
  have hi4 : IntervalIntegrable (fun σ ↦ iteratedDerivWithin 4 g (Icc 0 1) σ * φRep σ) volume 0 1 :=
    ((hg'.1.continuousOn_iteratedDerivWithin le_rfl hs).mul
      hφRep_cont).intervalIntegrable_of_Icc zero_le_one
  have hrew : (fun σ ↦ (g σ - ℓ₁ ^ 2 * iteratedDerivWithin 2 g (Icc 0 1) σ +
      ℓ₂ ^ 4 * iteratedDerivWithin 4 g (Icc 0 1) σ) * φRep σ) =
      fun σ ↦ g σ * φRep σ - ℓ₁ ^ 2 * (iteratedDerivWithin 2 g (Icc 0 1) σ * φRep σ) +
        ℓ₂ ^ 4 * (iteratedDerivWithin 4 g (Icc 0 1) σ * φRep σ) :=
    funext fun _ ↦ by ring
  rw [hrew, intervalIntegral.integral_add (hi0.sub (hi2.const_mul (ℓ₁ ^ 2)))
      (hi4.const_mul (ℓ₂ ^ 4)),
    intervalIntegral.integral_sub hi0 (hi2.const_mul (ℓ₁ ^ 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- Fourth-order low-pass spectral filter gain $(1 + \ell_1^2 w^2 + \ell_2^4 w^4)^{-1}$. -/
def fourthOrderFilterGain (ℓ₁ ℓ₂ w : ℝ) : ℝ := (1 + ℓ₁ ^ 2 * w ^ 2 + ℓ₂ ^ 4 * w ^ 4)⁻¹

theorem fourthOrderFilterGain_def (ℓ₁ ℓ₂ w : ℝ) :
    fourthOrderFilterGain ℓ₁ ℓ₂ w = (1 + ℓ₁ ^ 2 * w ^ 2 + ℓ₂ ^ 4 * w ^ 4)⁻¹ := by rfl

/-- `fourthOrderFilterGain` is strictly positive for all $\ell_1, \ell_2, w \in \mathbb{R}$. -/
theorem fourthOrderFilterGain_pos (ℓ₁ ℓ₂ w : ℝ) : 0 < fourthOrderFilterGain ℓ₁ ℓ₂ w := by
  rw [fourthOrderFilterGain_def]; positivity

/-- `fourthOrderFilterGain` is bounded above by $1$. -/
theorem fourthOrderFilterGain_le_one (ℓ₁ ℓ₂ w : ℝ) : fourthOrderFilterGain ℓ₁ ℓ₂ w ≤ 1 := by
  rw [fourthOrderFilterGain_def]
  have h1 : 0 ≤ ℓ₁ ^ 2 * w ^ 2 := by positivity
  have h2 : 0 ≤ ℓ₂ ^ 4 * w ^ 4 := by positivity
  exact inv_le_one_of_one_le₀ (by linarith)

/-- Exact cosine eigenbasis solutions of `SolvesFourthOrderRieszBVP`: for every $k \in \mathbb{N}$
and $\ell_1, \ell_2 \in \mathbb{R}$,
$(1 + \ell_1^2 (k\pi)^2 + \ell_2^4 (k\pi)^4)^{-1} \cos(k\pi\sigma)$ solves the fourth-order BVP
with source $\cos(k\pi\sigma)$. -/
theorem solvesFourthOrderRieszBVP_cosMode (ℓ₁ ℓ₂ : ℝ) (k : ℕ) :
    SolvesFourthOrderRieszBVP ℓ₁ ℓ₂ (fun σ ↦ Real.cos (k * Real.pi * σ))
      (fun σ ↦ fourthOrderFilterGain ℓ₁ ℓ₂ (k * Real.pi) * Real.cos (k * Real.pi * σ)) := by
  set w : ℝ := k * Real.pi
  set c : ℝ := fourthOrderFilterGain ℓ₁ ℓ₂ w
  have hmem := cosMode_mem_closureControlSubmodule k
  rw [mem_closureControlSubmodule_iff, isClosureControl_def] at hmem
  have hcos_cd : ContDiff ℝ 4 (fun σ ↦ Real.cos (w * σ)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hcd : ContDiff ℝ 4 (fun σ ↦ c * Real.cos (w * σ)) := contDiff_const.mul hcos_cd
  have hmode : (fun σ : ℝ ↦ Real.cos (w * σ)) = fun σ ↦ Real.cos (k * Real.pi * σ) :=
    funext fun σ ↦ by ring
  have hd1 : iteratedDeriv 1 (fun σ ↦ Real.cos (w * σ)) = fun σ ↦ -w * Real.sin (w * σ) :=
    funext fun σ ↦ by rw [iteratedDeriv_one, (hasDerivAt_cos_mul w σ).deriv]; ring
  have hd2 : iteratedDeriv 2 (fun σ ↦ Real.cos (w * σ)) = fun σ ↦ -(w ^ 2 * Real.cos (w * σ)) :=
    funext fun σ ↦ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, hd1]
      rw [((hasDerivAt_sin_mul w σ).const_mul (-w)).deriv]; ring
  have hd3 : iteratedDeriv 3 (fun σ ↦ Real.cos (w * σ)) = fun σ ↦ w ^ 3 * Real.sin (w * σ) :=
    funext fun σ ↦ by
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2]
      convert (((hasDerivAt_cos_mul w σ).const_mul (w ^ 2)).neg).deriv using 1; ring
  have hd4 : iteratedDeriv 4 (fun σ ↦ Real.cos (w * σ)) = fun σ ↦ w ^ 4 * Real.cos (w * σ) :=
    funext fun σ ↦ by
      rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, hd3]
      rw [((hasDerivAt_sin_mul w σ).const_mul (w ^ 3)).deriv]; ring
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hcmul (n : ℕ) (σ : ℝ) :
      iteratedDerivWithin n (fun r ↦ c * Real.cos (w * r)) (Icc 0 1) σ =
        c * iteratedDerivWithin n (fun r ↦ Real.cos (w * r)) (Icc 0 1) σ :=
    iteratedDerivWithin_const_mul_field c _
  change SolvesFourthOrderRieszBVP ℓ₁ ℓ₂ (fun σ ↦ Real.cos (w * σ)) (fun σ ↦ c * Real.cos (w * σ))
  rw [solvesFourthOrderRieszBVP_def]
  refine ⟨hcd.contDiffOn, fun σ hσ ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have hσI : σ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hσ
    rw [hcmul 2 σ, hcmul 4 σ,
      iteratedDerivWithin_eq_iteratedDeriv hs (hcos_cd.contDiffAt.of_le (by norm_num)) hσI,
      iteratedDerivWithin_eq_iteratedDeriv hs hcos_cd.contDiffAt hσI, hd2, hd4]
    have hc : c * (1 + ℓ₁ ^ 2 * w ^ 2 + ℓ₂ ^ 4 * w ^ 4) = 1 := by
      dsimp only [c]; rw [fourthOrderFilterGain_def]; exact inv_mul_cancel₀ (by positivity)
    linear_combination Real.cos (w * σ) * hc
  · rw [hcmul 1 0, hmode, hmem.2.1, mul_zero]
  · rw [hcmul 1 1, hmode, hmem.2.2.1, mul_zero]
  · rw [hcmul 3 0, hmode, hmem.2.2.2.1, mul_zero]
  · rw [hcmul 3 1, hmode, hmem.2.2.2.2, mul_zero]

end FourthOrderBVP

end Papers.arxiv_2312_01929
