module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenzheng Guo, Jing Zhao, Qiao-Li Dong, "A stochastic two-step inertial Bregman proximal
alternating linearized minimization algorithm for nonconvex and nonsmooth problems",
arXiv:2307.05287 (v1), https://arxiv.org/abs/2307.05287. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Preliminaries for Two-Step Inertial Bregman Proximal Alternating Linearized Minimization

This module formalizes the variational-analytic, convex-analytic, and Bregman-proximal
preliminaries of Chenzheng Guo, Jing Zhao, and Qiao-Li Dong, *"A stochastic two-step inertial
Bregman proximal alternating linearized minimization algorithm for nonconvex and nonsmooth
problems"*, `arXiv:2307.05287v1` (Section 2):

1. **Effective domain, subgradient distance, and Kurdyka–Łojasiewicz exponent**: `effDom`,
   `subgradDist`, the guarded equivalence `satisfiesSubdiffKLOn_iff_subgradDist`, the power-law
   KŁ exponent predicate `HasKLExponentAt` (`ϑ ∈ [0, 1)`), its power-inequality characterization,
   exponent monotonicity, and nonsmooth semialgebraic existence bridges.
2. **Convexity and `θ`-strong convexity**: extended-real predicates `IsConvexEReal` and
   `IsStronglyConvexEReal` on `effDom F`, bridges to `ConvexOn` and `StrongConvexOn` for real-valued
   functions, and first-order Hilbert-gradient tangent characterizations.
3. **Bregman distance, descent lemma, and two-step inertial Bregman proximal inequalities**: inner
   gradient representation and strong-convexity quadratic lower bound for `bregmanDivergence`, the
   two-sided Lipschitz-gradient Taylor bound, the two-step inertial Bregman proximal objective
   `inertialBregmanSubObj`, its three-point majorization inequality, limiting-subdifferential Fermat
   optimality, and one-step sufficient decrease (for both `E → EReal` and `E → ℝ`).

## Main declarations

- `effDom`, `effDom_def`, `mem_effDom_iff`, `effDom_coe`.
- `subgradDist`, `subgradDist_def`, `subgradDist_nonneg`, `subgradDist_le_norm_of_mem`,
  `subgradDist_le_norm_of_toDual_mem`, `subgradDist_eq_zero_of_zero_mem`,
  `satisfiesSubdiffKLOn_iff_subgradDist`, `one_le_deriv_mul_subgradDist_of_satisfiesSubdiffKLOn`.
- `HasKLExponentAt`, `hasKLExponentAt_def`, `hasKLExponentAt_iff`,
  `hasKLExponentAt_iff_hasSubdiffLojasiewiczAt`, `HasKLExponentAt.hasLocalSubdiffKLAt`,
  `HasKLExponentAt.mono_exponent`, `hasKLExponentAt_iff_exists_rpow_le_norm`,
  `hasKLExponentAt_comp_continuousLinearEquiv`,
  `exists_hasKLExponentAt_of_isSemialgebraicEReal`,
  `exists_hasKLExponentAt_of_isSemialgebraicEReal_comp`.
- `IsConvexEReal`, `isConvexEReal_def`, `isConvexEReal_iff`, `isConvexEReal_coe_iff`,
  `IsStronglyConvexEReal`, `isStronglyConvexEReal_def`, `isStronglyConvexEReal_iff`,
  `isStronglyConvexEReal_coe_iff`, `IsStronglyConvexEReal.isConvexEReal`,
  `isStronglyConvexEReal_iff_isConvexEReal_sub`, `convexOn_univ_iff_grad_tangent`,
  `strongConvexOn_univ_iff_grad_tangent`.
- `bregmanDivergence_eq_inner_grad`, `bregmanDivergence_eq_inner_gradient`,
  `half_mul_norm_sq_le_bregmanDivergence`, `abs_sub_sub_inner_grad_le`,
  `le_add_inner_grad_add_half_mul_norm_sq`.
- `inertialBregmanSubObj`, `inertialBregmanSubObj_def`, `inertialBregmanSubObj_apply`,
  `bregman_two_step_prox_le`, `bregman_two_step_prox_real_le`,
  `toDual_mem_limitingSubdiff_of_isMinOn_inertialBregmanSubObj`,
  `bregman_sufficient_decrease`, `bregman_sufficient_decrease_real`.

## Source correspondence

Anchored to `arXiv:2307.05287v1`, Section 2:
- Definition 2.1 and `(2.011)`: `effDom`, `subgradDist`,
  `satisfiesSubdiffKLOn_iff_subgradDist`, `HasKLExponentAt`,
  `hasKLExponentAt_iff_exists_rpow_le_norm`, `exists_hasKLExponentAt_of_isSemialgebraicEReal`.
- Definition 2.2 (lines 189–201): `IsConvexEReal`, `IsStronglyConvexEReal`,
  `isStronglyConvexEReal_iff_isConvexEReal_sub`, `convexOn_univ_iff_grad_tangent`,
  `strongConvexOn_univ_iff_grad_tangent`.
- Definition 2.3 and `(2.4)`: `bregmanDivergence_eq_inner_grad`,
  `half_mul_norm_sq_le_bregmanDivergence`.
- Lemma 2.1 (`\label{lem20}`, `(2.0)`): `abs_sub_sub_inner_grad_le`,
  `le_add_inner_grad_add_half_mul_norm_sq`.
- Lemma 2.2 (`\label{lem21}`, `(2.5)`): `inertialBregmanSubObj`, `bregman_two_step_prox_le`,
  `bregman_two_step_prox_real_le`, `toDual_mem_limitingSubdiff_of_isMinOn_inertialBregmanSubObj`.
- Lemma 2.3 (`\label{lem22}`, `(2.8)`): `bregman_sufficient_decrease`,
  `bregman_sufficient_decrease_real`.

## Formalization Notes

None.
-/

public section

open Filter Optimization Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2307_05287

/-! ### 1. Effective Domain, Subgradient Distance, and Kurdyka–Łojasiewicz Exponent -/

section EffDom

/-- The effective domain `{x | F x ≠ ⊥ ∧ F x ≠ ⊤}` of an extended-real-valued function
`F : E → EReal`. -/
def effDom {E : Type*} (F : E → EReal) : Set E :=
  {x | F x ≠ ⊥ ∧ F x ≠ ⊤}

theorem effDom_def {E : Type*} (F : E → EReal) : effDom F = {x | F x ≠ ⊥ ∧ F x ≠ ⊤} := by rfl

@[simp, grind =]
theorem mem_effDom_iff {E : Type*} {F : E → EReal} {x : E} :
    x ∈ effDom F ↔ F x ≠ ⊥ ∧ F x ≠ ⊤ := Iff.rfl

@[simp]
theorem effDom_coe {E : Type*} (f : E → ℝ) : effDom (fun x ↦ (f x : EReal)) = Set.univ := by
  ext x; simp [EReal.coe_ne_bot, EReal.coe_ne_top]

end EffDom

section SubgradDist

/-- The distance `Metric.infDist 0 (VariationalAnalysis.limitingSubdiff φ x)` from `0` to the
limiting subdifferential of `φ : E → EReal` at `x` in the dual operator norm. When
`limitingSubdiff φ x` is empty, `Metric.infDist` defaults to `0`; lower bounds are guarded by
nonemptiness of `limitingSubdiff φ x`. -/
noncomputable def subgradDist {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → EReal) (x : E) : ℝ :=
  Metric.infDist (0 : E →L[ℝ] ℝ) (VariationalAnalysis.limitingSubdiff φ x)

theorem subgradDist_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → EReal) (x : E) :
    subgradDist φ x = Metric.infDist (0 : E →L[ℝ] ℝ) (VariationalAnalysis.limitingSubdiff φ x) := by
  rfl

/-- `subgradDist φ x` is always nonnegative. -/
theorem subgradDist_nonneg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → EReal) (x : E) : 0 ≤ subgradDist φ x := by
  rw [subgradDist_def]; exact Metric.infDist_nonneg

/-- Every limiting subgradient `ξ ∈ limitingSubdiff φ x` bounds `subgradDist φ x` from above by
`‖ξ‖`. -/
theorem subgradDist_le_norm_of_mem {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ}
    (hξ : ξ ∈ VariationalAnalysis.limitingSubdiff φ x) : subgradDist φ x ≤ ‖ξ‖ := by
  rw [subgradDist_def]
  simpa only [dist_zero_left] using Metric.infDist_le_dist_of_mem (x := (0 : E →L[ℝ] ℝ)) hξ

/-- On a real Hilbert space `H`, if the Riesz dual functional of `v : H` belongs to
`limitingSubdiff φ x`, then `subgradDist φ x ≤ ‖v‖`. -/
theorem subgradDist_le_norm_of_toDual_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal} {x v : H}
    (hv : InnerProductSpace.toDual ℝ H v ∈ VariationalAnalysis.limitingSubdiff φ x) :
    subgradDist φ x ≤ ‖v‖ :=
  (subgradDist_le_norm_of_mem hv).trans_eq ((InnerProductSpace.toDual ℝ H).norm_map v)

/-- At any critical point (`0 ∈ limitingSubdiff φ x`), `subgradDist φ x = 0`. -/
theorem subgradDist_eq_zero_of_zero_mem {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {x : E}
    (h0 : (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ x) : subgradDist φ x = 0 := by
  rw [subgradDist_def]; exact Metric.infDist_zero_of_mem h0

end SubgradDist

section KLExponent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Guarded characterization of `VariationalAnalysis.SatisfiesSubdiffKLOn` in terms of
`subgradDist`: `φ` satisfies the subdifferential Kurdyka–Łojasiewicz inequality on `U` at level
`c_star` over `(c_star, c_star + η)` with desingularizing function `ψ` if and only if
`IsDesingularizingOn η ψ` holds and `1 ≤ deriv ψ ((φ x).toReal - c_star) * subgradDist φ x` at
every `x ∈ U ∩ effDom φ` with `(φ x).toReal ∈ (c_star, c_star + η)` and nonempty
`limitingSubdiff φ x`. -/
theorem satisfiesSubdiffKLOn_iff_subgradDist {φ : E → EReal} {U : Set E} {c_star η : ℝ}
    {ψ : ℝ → ℝ} :
    VariationalAnalysis.SatisfiesSubdiffKLOn φ U c_star η ψ ↔
      TauCeti.IsDesingularizingOn η ψ ∧
        ∀ x ∈ U, x ∈ effDom φ → (φ x).toReal ∈ Ioo c_star (c_star + η) →
          (VariationalAnalysis.limitingSubdiff φ x).Nonempty →
            1 ≤ deriv ψ ((φ x).toReal - c_star) * subgradDist φ x := by
  rw [VariationalAnalysis.satisfiesSubdiffKLOn_iff]
  refine and_congr_right fun hψ ↦ ⟨fun h x hx hdom hval hne ↦ ?_,
    fun h x hx hbot htop hval ξ hξ ↦ ?_⟩
  · have hr : (φ x).toReal - c_star ∈ Ioo 0 η := ⟨sub_pos.mpr hval.1, by linarith [hval.2]⟩
    rw [subgradDist_def,
      ← VariationalAnalysis.infDist_zero_limitingSubdiff_iff_forall_le hne (hψ.deriv_pos hr).le]
    exact h x hx hdom.1 hdom.2 hval
  · have hr : (φ x).toReal - c_star ∈ Ioo 0 η := ⟨sub_pos.mpr hval.1, by linarith [hval.2]⟩
    have hdist := h x hx ⟨hbot, htop⟩ hval ⟨ξ, hξ⟩
    rw [subgradDist_def, ← VariationalAnalysis.infDist_zero_limitingSubdiff_iff_forall_le ⟨ξ, hξ⟩
      (hψ.deriv_pos hr).le] at hdist
    exact hdist ξ hξ

/-- Direct `subgradDist` lower bound extracted from `VariationalAnalysis.SatisfiesSubdiffKLOn` at a
point with nonempty limiting subdifferential. -/
theorem one_le_deriv_mul_subgradDist_of_satisfiesSubdiffKLOn {φ : E → EReal} {U : Set E}
    {c_star η : ℝ} {ψ : ℝ → ℝ}
    (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn φ U c_star η ψ)
    {x : E} (hx : x ∈ U) (hdom : x ∈ effDom φ) (hval : (φ x).toReal ∈ Ioo c_star (c_star + η))
    (hne : (VariationalAnalysis.limitingSubdiff φ x).Nonempty) :
    1 ≤ deriv ψ ((φ x).toReal - c_star) * subgradDist φ x :=
  (satisfiesSubdiffKLOn_iff_subgradDist.mp hkl).2 x hx hdom hval hne

/-- An extended-real functional `φ : E → EReal` has *Kurdyka–Łojasiewicz exponent `ϑ ∈ [0, 1)`* at
`x₀` if `φ x₀` is finite and `φ` satisfies `VariationalAnalysis.SatisfiesSubdiffKLOn` on a
neighborhood of `x₀` with power desingularizing profile `TauCeti.lojasiewiczProfile c ϑ` for some
`c > 0` and horizon `η > 0`. -/
def HasKLExponentAt (φ : E → EReal) (x₀ : E) (ϑ : ℝ) : Prop :=
  ϑ ∈ Ico 0 1 ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
    ∃ U ∈ 𝓝 x₀, ∃ η c : ℝ, 0 < c ∧
      VariationalAnalysis.SatisfiesSubdiffKLOn φ U (φ x₀).toReal η
        (TauCeti.lojasiewiczProfile c ϑ)

theorem hasKLExponentAt_def (φ : E → EReal) (x₀ : E) (ϑ : ℝ) :
    HasKLExponentAt φ x₀ ϑ =
      (ϑ ∈ Ico 0 1 ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
        ∃ U ∈ 𝓝 x₀, ∃ η c : ℝ, 0 < c ∧
          VariationalAnalysis.SatisfiesSubdiffKLOn φ U (φ x₀).toReal η
            (TauCeti.lojasiewiczProfile c ϑ)) := by rfl

@[simp, grind =]
theorem hasKLExponentAt_iff {φ : E → EReal} {x₀ : E} {ϑ : ℝ} :
    HasKLExponentAt φ x₀ ϑ ↔
      ϑ ∈ Ico 0 1 ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
        ∃ U ∈ 𝓝 x₀, ∃ η c : ℝ, 0 < c ∧
          VariationalAnalysis.SatisfiesSubdiffKLOn φ U (φ x₀).toReal η
            (TauCeti.lojasiewiczProfile c ϑ) := Iff.rfl

/-- For strictly positive exponents `0 < ϑ`, `HasKLExponentAt φ x₀ ϑ` agrees with
`VariationalAnalysis.HasSubdiffLojasiewiczAt φ x₀ ϑ`. -/
theorem hasKLExponentAt_iff_hasSubdiffLojasiewiczAt {φ : E → EReal} {x₀ : E} {ϑ : ℝ}
    (hϑ : 0 < ϑ) :
    HasKLExponentAt φ x₀ ϑ ↔ VariationalAnalysis.HasSubdiffLojasiewiczAt φ x₀ ϑ := by
  rw [hasKLExponentAt_iff, VariationalAnalysis.hasSubdiffLojasiewiczAt_iff]
  exact and_congr_left' ⟨fun h ↦ ⟨hϑ, h.2⟩, fun h ↦ ⟨h.1.le, h.2⟩⟩

/-- Every functional with Kurdyka–Łojasiewicz exponent `ϑ` at `x₀` satisfies
`VariationalAnalysis.HasLocalSubdiffKLAt φ x₀`. -/
theorem HasKLExponentAt.hasLocalSubdiffKLAt {φ : E → EReal} {x₀ : E} {ϑ : ℝ}
    (h : HasKLExponentAt φ x₀ ϑ) : VariationalAnalysis.HasLocalSubdiffKLAt φ x₀ := by
  rcases h with ⟨_, hbot, htop, U, hU, η, c, _, hsat⟩
  exact ⟨hbot, htop, U, hU, η, TauCeti.lojasiewiczProfile c ϑ, hsat⟩

/-- Power-inequality characterization of `HasKLExponentAt`: `φ` has KŁ exponent `ϑ ∈ [0, 1)` at
`x₀` if and only if `φ x₀` is finite and `((φ x).toReal - (φ x₀).toReal) ^ ϑ ≤ C * ‖ξ‖` holds for
some `C > 0`, `η > 0`, and `U ∈ 𝓝 x₀` whenever `x ∈ U ∩ effDom φ`,
`(φ x).toReal ∈ ((φ x₀).toReal, (φ x₀).toReal + η)`, and `ξ ∈ limitingSubdiff φ x`. -/
theorem hasKLExponentAt_iff_exists_rpow_le_norm {φ : E → EReal} {x₀ : E} {ϑ : ℝ} :
    HasKLExponentAt φ x₀ ϑ ↔
      ϑ ∈ Ico 0 1 ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
        ∃ U ∈ 𝓝 x₀, ∃ η > (0 : ℝ), ∃ C > (0 : ℝ),
          ∀ x ∈ U, φ x ≠ ⊥ → φ x ≠ ⊤ →
            (φ x).toReal ∈ Ioo (φ x₀).toReal ((φ x₀).toReal + η) →
            ∀ ξ ∈ VariationalAnalysis.limitingSubdiff φ x,
              ((φ x).toReal - (φ x₀).toReal) ^ ϑ ≤ C * ‖ξ‖ := by
  constructor
  · rintro ⟨hϑ, hbot, htop, U, hU, η, C, hC, hsat⟩
    rw [VariationalAnalysis.satisfiesSubdiffKLOn_iff] at hsat
    rcases hsat with ⟨hdes, hkl⟩
    refine ⟨hϑ, hbot, htop, U, hU, η, hdes.eta_pos, C, hC, fun x hx hxbot hxtop hxval ξ hξ ↦ ?_⟩
    set t : ℝ := (φ x).toReal - (φ x₀).toReal
    have ht_pos : 0 < t := sub_pos.mpr hxval.1
    have htϑ_pos : 0 < t ^ ϑ := Real.rpow_pos_of_pos ht_pos ϑ
    have h1 := hkl x hx hxbot hxtop hxval ξ hξ
    rw [TauCeti.deriv_lojasiewiczProfile hϑ.2 ht_pos, Real.rpow_neg ht_pos.le] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 htϑ_pos.le
    have hrhs : t ^ ϑ * (C * (t ^ ϑ)⁻¹ * ‖ξ‖) = C * ‖ξ‖ := by field_simp [htϑ_pos.ne']
    linarith
  · rintro ⟨hϑ, hbot, htop, U, hU, η, hη, C, hC, hkl⟩
    refine ⟨hϑ, hbot, htop, U, hU, η, C, hC, ?_⟩
    rw [VariationalAnalysis.satisfiesSubdiffKLOn_iff]
    refine ⟨TauCeti.isDesingularizingOn_lojasiewiczProfile hη hC hϑ,
      fun x hx hxbot hxtop hxval ξ hξ ↦ ?_⟩
    set t : ℝ := (φ x).toReal - (φ x₀).toReal
    have ht_pos : 0 < t := sub_pos.mpr hxval.1
    have htϑ_pos : 0 < t ^ ϑ := Real.rpow_pos_of_pos ht_pos ϑ
    rw [TauCeti.deriv_lojasiewiczProfile hϑ.2 ht_pos, Real.rpow_neg ht_pos.le]
    have hmul := mul_le_mul_of_nonneg_left (hkl x hx hxbot hxtop hxval ξ hξ)
      (inv_pos.mpr htϑ_pos).le
    have hlhs : (t ^ ϑ)⁻¹ * t ^ ϑ = 1 := inv_mul_cancel₀ htϑ_pos.ne'
    have hrhs : (t ^ ϑ)⁻¹ * (C * ‖ξ‖) = C * (t ^ ϑ)⁻¹ * ‖ξ‖ := by ring
    linarith

/-- Monotonicity of `HasKLExponentAt` in the exponent `0 ≤ ϑ₁ ≤ ϑ₂ < 1`. -/
theorem HasKLExponentAt.mono_exponent {φ : E → EReal} {x₀ : E} {ϑ₁ ϑ₂ : ℝ}
    (h : HasKLExponentAt φ x₀ ϑ₁) (hle : ϑ₁ ≤ ϑ₂) (hlt : ϑ₂ < 1) :
    HasKLExponentAt φ x₀ ϑ₂ := by
  rw [hasKLExponentAt_iff_exists_rpow_le_norm] at h ⊢
  rcases h with ⟨hϑ₁, hbot, htop, U, hU, η, hη, C, hC, hkl⟩
  refine ⟨⟨hϑ₁.1.trans hle, hlt⟩, hbot, htop, U, hU, min η 1, lt_min hη zero_lt_one, C, hC,
    fun x hx hxbot hxtop hxval ξ hξ ↦ ?_⟩
  have ht_pos : 0 < (φ x).toReal - (φ x₀).toReal := sub_pos.mpr hxval.1
  have ht_le1 : (φ x).toReal - (φ x₀).toReal ≤ 1 := by linarith [hxval.2, min_le_right η 1]
  exact (Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1 hle).trans
    (hkl x hx hxbot hxtop ⟨hxval.1, by linarith [hxval.2, min_le_left η 1]⟩ ξ hξ)

private lemma hasKLExponentAt_comp_continuousLinearEquiv_of {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {ψ : B → EReal} (e : A ≃L[ℝ] B) {a : A} {ϑ : ℝ} (h : HasKLExponentAt ψ (e a) ϑ) :
    HasKLExponentAt (ψ ∘ e) a ϑ := by
  rw [hasKLExponentAt_iff_exists_rpow_le_norm] at h ⊢
  rcases h with ⟨hϑ, hbot, htop, U, hU, η, hη, C, hC, hkl⟩
  let M : ℝ := ‖(e.symm : B →L[ℝ] A)‖ + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨hϑ, hbot, htop, e ⁻¹' U, (e.continuous.continuousAt (x := a)).preimage_mem_nhds hU,
    η, hη, C * M, mul_pos hC hM_pos, fun y hy hybot hytop hyval ζ hζ ↦ ?_⟩
  dsimp only [Function.comp_apply] at hybot hytop hyval ⊢
  set ξ : B →L[ℝ] ℝ := ζ.comp (e.symm : B →L[ℝ] A)
  have hξ_comp : ξ.comp (e : A →L[ℝ] B) = ζ := by ext v; simp [ξ]
  have hξ_mem : ξ ∈ VariationalAnalysis.limitingSubdiff ψ (e y) :=
    (VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv e).mp (by rwa [hξ_comp])
  have hnorm : ‖ξ‖ ≤ M * ‖ζ‖ :=
    (ζ.opNorm_comp_le (e.symm : B →L[ℝ] A)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg ζ))
  calc ((ψ (e y)).toReal - (ψ (e a)).toReal) ^ ϑ
      ≤ C * ‖ξ‖ := hkl (e y) hy hybot hytop hyval ξ hξ_mem
    _ ≤ C * (M * ‖ζ‖) := mul_le_mul_of_nonneg_left hnorm hC.le
    _ = C * M * ‖ζ‖ := (mul_assoc C M ‖ζ‖).symm

/-- Linear-homeomorphism invariance of `HasKLExponentAt`. -/
theorem hasKLExponentAt_comp_continuousLinearEquiv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : F → EReal} (e : E ≃L[ℝ] F) {x : E} {ϑ : ℝ} :
    HasKLExponentAt (φ ∘ e) x ϑ ↔ HasKLExponentAt φ (e x) ϑ := by
  refine ⟨fun h ↦ ?_, hasKLExponentAt_comp_continuousLinearEquiv_of e⟩
  have hback := hasKLExponentAt_comp_continuousLinearEquiv_of (ψ := φ ∘ e) e.symm (a := e x)
    (by rwa [ContinuousLinearEquiv.symm_apply_apply])
  have hcomp : (φ ∘ e) ∘ e.symm = φ := by ext y; simp
  rwa [hcomp] at hback

/-- Every semialgebraic extended-real functional `φ : (Fin n → ℝ) → EReal` admits a
Kurdyka–Łojasiewicz exponent `ϑ ∈ [0, 1)` at every finite point `x₀` (`φ x₀ ≠ ⊤`). -/
theorem exists_hasKLExponentAt_of_isSemialgebraicEReal {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    (hφ : VariationalAnalysis.IsSemialgebraicEReal φ) {x₀ : Fin n → ℝ} (htop : φ x₀ ≠ ⊤) :
    ∃ ϑ : ℝ, HasKLExponentAt φ x₀ ϑ := by
  obtain ⟨U, hU, η, c, ϑ, hc, hϑ, hkl⟩ :=
    VariationalAnalysis.exists_lojasiewiczProfile_subdiffKL_of_isSemialgebraicEReal hφ x₀
  rw [VariationalAnalysis.isSemialgebraicEReal_iff] at hφ
  exact ⟨ϑ, hϑ, hφ.1 x₀, htop, U, hU, η, c, hc, hkl⟩

/-- Coordinate-free semialgebraic Kurdyka–Łojasiewicz exponent existence: if `φ ∘ e` is
semialgebraic along a continuous linear equivalence `e : (Fin n → ℝ) ≃L[ℝ] E` and `x₀ ∈ effDom φ`,
then `φ` admits a Kurdyka–Łojasiewicz exponent `ϑ ∈ [0, 1)` at `x₀`. -/
theorem exists_hasKLExponentAt_of_isSemialgebraicEReal_comp {n : ℕ} {φ : E → EReal}
    (e : (Fin n → ℝ) ≃L[ℝ] E) (hφ : VariationalAnalysis.IsSemialgebraicEReal (φ ∘ e))
    {x₀ : E} (hx₀ : x₀ ∈ effDom φ) : ∃ ϑ : ℝ, HasKLExponentAt φ x₀ ϑ := by
  have htop : (φ ∘ e) (e.symm x₀) ≠ ⊤ := by simpa using hx₀.2
  obtain ⟨ϑ, hϑ⟩ := exists_hasKLExponentAt_of_isSemialgebraicEReal hφ htop
  exact ⟨ϑ, by simpa using
    (hasKLExponentAt_comp_continuousLinearEquiv e (x := e.symm x₀) (ϑ := ϑ)).mp hϑ⟩

end KLExponent

/-! ### 2. Convexity and `θ`-Strong Convexity -/

section ConvexityEReal

/-- An extended-real-valued function `F : E → EReal` on a real module `E` is convex on its
effective domain if `effDom F` is convex and
`F (α • x + (1 - α) • y) ≤ ((α * (F x).toReal + (1 - α) * (F y).toReal : ℝ) : EReal)`
for all `x, y ∈ effDom F` and `α ∈ Set.Icc 0 1`. -/
def IsConvexEReal {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E → EReal) : Prop :=
  Convex ℝ (effDom F) ∧
    ∀ x ∈ effDom F, ∀ y ∈ effDom F, ∀ α ∈ Icc (0 : ℝ) 1,
      F (α • x + (1 - α) • y) ≤ ((α * (F x).toReal + (1 - α) * (F y).toReal : ℝ) : EReal)

theorem isConvexEReal_def {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E → EReal) :
    IsConvexEReal F =
      (Convex ℝ (effDom F) ∧
        ∀ x ∈ effDom F, ∀ y ∈ effDom F, ∀ α ∈ Icc (0 : ℝ) 1,
          F (α • x + (1 - α) • y) ≤
            ((α * (F x).toReal + (1 - α) * (F y).toReal : ℝ) : EReal)) := by rfl

@[simp, grind =]
theorem isConvexEReal_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {F : E → EReal} :
    IsConvexEReal F ↔
      Convex ℝ (effDom F) ∧
        ∀ x ∈ effDom F, ∀ y ∈ effDom F, ∀ α ∈ Icc (0 : ℝ) 1,
          F (α • x + (1 - α) • y) ≤
            ((α * (F x).toReal + (1 - α) * (F y).toReal : ℝ) : EReal) := Iff.rfl

/-- Equivalence between `IsConvexEReal` of a coerced real-valued function and `ConvexOn ℝ univ`. -/
theorem isConvexEReal_coe_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} :
    IsConvexEReal (fun x ↦ (f x : EReal)) ↔ ConvexOn ℝ univ f := by
  rw [isConvexEReal_iff]
  simp only [effDom_coe, convex_univ, mem_univ, forall_const, EReal.toReal_coe,
    EReal.coe_le_coe_iff, mem_Icc, true_and]
  refine ⟨fun h ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, fun hf x y α hα ↦ ?_⟩
  · have hb_eq : b = 1 - a := by linarith
    simpa only [hb_eq, smul_eq_mul] using h x y a ⟨ha, by linarith⟩
  · simpa only [smul_eq_mul] using
      hf.2 (mem_univ x) (mem_univ y) hα.1 (sub_nonneg.mpr hα.2) (add_sub_cancel α 1)

/-- An extended-real-valued function `F : E → EReal` on a real normed space `E` is `θ`-strongly
convex (`0 < θ`) on its effective domain if `effDom F` is convex and
`F (α • x + (1 - α) • y) ≤ ((α * (F x).toReal + (1 - α) * (F y).toReal -
  (1 / 2) * θ * α * (1 - α) * ‖x - y‖ ^ 2 : ℝ) : EReal)`
for all `x, y ∈ effDom F` and `α ∈ Set.Icc 0 1`. -/
def IsStronglyConvexEReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : ℝ) (F : E → EReal) : Prop :=
  0 < θ ∧ Convex ℝ (effDom F) ∧
    ∀ x ∈ effDom F, ∀ y ∈ effDom F, ∀ α ∈ Icc (0 : ℝ) 1,
      F (α • x + (1 - α) • y) ≤
        ((α * (F x).toReal + (1 - α) * (F y).toReal -
          (1 / 2) * θ * α * (1 - α) * ‖x - y‖ ^ 2 : ℝ) : EReal)

theorem isStronglyConvexEReal_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : ℝ) (F : E → EReal) :
    IsStronglyConvexEReal θ F =
      (0 < θ ∧ Convex ℝ (effDom F) ∧
        ∀ x ∈ effDom F, ∀ y ∈ effDom F, ∀ α ∈ Icc (0 : ℝ) 1,
          F (α • x + (1 - α) • y) ≤
            ((α * (F x).toReal + (1 - α) * (F y).toReal -
              (1 / 2) * θ * α * (1 - α) * ‖x - y‖ ^ 2 : ℝ) : EReal)) := by rfl

@[simp, grind =]
theorem isStronglyConvexEReal_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} {F : E → EReal} :
    IsStronglyConvexEReal θ F ↔
      0 < θ ∧ Convex ℝ (effDom F) ∧
        ∀ x ∈ effDom F, ∀ y ∈ effDom F, ∀ α ∈ Icc (0 : ℝ) 1,
          F (α • x + (1 - α) • y) ≤
            ((α * (F x).toReal + (1 - α) * (F y).toReal -
              (1 / 2) * θ * α * (1 - α) * ‖x - y‖ ^ 2 : ℝ) : EReal) := Iff.rfl

/-- Every `θ`-strongly convex extended-real function (`IsStronglyConvexEReal θ F`) is convex
(`IsConvexEReal F`). -/
theorem IsStronglyConvexEReal.isConvexEReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {θ : ℝ} {F : E → EReal} (h : IsStronglyConvexEReal θ F) :
    IsConvexEReal F := by
  rcases h with ⟨hθ, hconv, hineq⟩
  refine ⟨hconv, fun x hx y hy α ⟨hα0, hα1⟩ ↦ (hineq x hx y hy α ⟨hα0, hα1⟩).trans ?_⟩
  rw [EReal.coe_le_coe_iff]
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hquad : 0 ≤ (1 / 2) * θ * α * (1 - α) * ‖x - y‖ ^ 2 := by positivity
  linarith

/-- Equivalence between `IsStronglyConvexEReal θ` of a coerced real-valued function and
`0 < θ ∧ StrongConvexOn univ θ`. -/
theorem isStronglyConvexEReal_coe_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} {f : E → ℝ} :
    IsStronglyConvexEReal θ (fun x ↦ (f x : EReal)) ↔ 0 < θ ∧ StrongConvexOn univ θ f := by
  rw [isStronglyConvexEReal_iff]
  simp only [effDom_coe, convex_univ, mem_univ, forall_const, EReal.toReal_coe,
    EReal.coe_le_coe_iff, mem_Icc, true_and]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩,
    fun hf x y α hα ↦ ?_⟩
  · have hb_eq : b = 1 - a := by linarith
    have h1 := h x y a ⟨ha, by linarith⟩
    simp only [smul_eq_mul, hb_eq]
    linarith
  · have h1 := hf.2 (mem_univ x) (mem_univ y) hα.1 (sub_nonneg.mpr hα.2) (add_sub_cancel α 1)
    simp only [smul_eq_mul] at h1
    linarith

/-- On a real inner product space `E`, `F : E → EReal` is `θ`-strongly convex if and only if
`0 < θ` and `x ↦ F x - ((θ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)` is convex (`IsConvexEReal`). -/
theorem isStronglyConvexEReal_iff_isConvexEReal_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {θ : ℝ} {F : E → EReal} :
    IsStronglyConvexEReal θ F ↔
      0 < θ ∧ IsConvexEReal (fun x ↦ F x - ((θ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  let G : E → EReal := fun x ↦ F x - ((θ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)
  have hdom : effDom G = effDom F := by
    ext x
    rw [mem_effDom_iff, mem_effDom_iff]
    dsimp only [G]
    set c : ℝ := θ / 2 * ‖x‖ ^ 2
    cases hFx : F x with
    | bot => simp
    | top => simp
    | coe r =>
      rw [← EReal.coe_sub]
      exact ⟨fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
        fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩⟩
  have htoReal : ∀ {x : E}, x ∈ effDom F → (G x).toReal = (F x).toReal - θ / 2 * ‖x‖ ^ 2 := by
    intro x hx
    conv_lhs =>
      dsimp only [G]
      rw [← EReal.coe_toReal hx.2 hx.1, ← EReal.coe_sub, EReal.toReal_coe]
  have hnorm_comb : ∀ (x y : E) (α : ℝ),
      ‖α • x + (1 - α) • y‖ ^ 2 =
        α * ‖x‖ ^ 2 + (1 - α) * ‖y‖ ^ 2 - α * (1 - α) * ‖x - y‖ ^ 2 := by
    intro x y α
    have hvec : α • x + (1 - α) • y = y + α • (x - y) := by module
    rw [hvec, norm_add_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs,
      sq_abs, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm y x]
    ring
  rw [isStronglyConvexEReal_iff, isConvexEReal_iff, hdom]
  refine and_congr_right fun _ ↦ and_congr_right fun hconv ↦
    forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦ forall₂_congr fun α hα ↦ ?_
  have hz : α • x + (1 - α) • y ∈ effDom F :=
    hconv hx hy hα.1 (sub_nonneg.mpr hα.2) (add_sub_cancel α 1)
  rw [htoReal hx, htoReal hy]
  conv_lhs => rw [← EReal.coe_toReal hz.2 hz.1]
  conv_rhs => rw [← EReal.coe_toReal hz.2 hz.1, ← EReal.coe_sub]
  rw [EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, hnorm_comb x y α]
  constructor <;> intro h <;> linarith

end ConvexityEReal

section HilbertGradientConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- First-order gradient tangent characterization of convexity on a real Hilbert space `E`:
if `F : E → ℝ` has gradient `gradF x` at every `x : E`, then `ConvexOn ℝ Set.univ F` holds if and
only if `F y + ⟪gradF y, x - y⟫_ℝ ≤ F x` for all `x, y : E`. -/
theorem convexOn_univ_iff_grad_tangent {F : E → ℝ} {gradF : E → E}
    (hgrad : ∀ x, HasGradientAt F (gradF x) x) :
    ConvexOn ℝ univ F ↔ ∀ x y : E, F y + ⟪gradF y, x - y⟫_ℝ ≤ F x := by
  rw [convexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun x _ ↦ (hgrad x).hasFDerivAt.hasFDerivWithinAt)]
  simp [InnerProductSpace.toDual_apply_apply]

/-- First-order gradient tangent characterization of `θ`-strong convexity on a real Hilbert space
`E`: if `F : E → ℝ` has gradient `gradF x` at every `x : E`, then `StrongConvexOn Set.univ θ F`
holds if and only if `F y + ⟪gradF y, x - y⟫_ℝ + θ / 2 * ‖x - y‖ ^ 2 ≤ F x` for all `x, y : E`. -/
theorem strongConvexOn_univ_iff_grad_tangent {F : E → ℝ} {gradF : E → E} {θ : ℝ}
    (hgrad : ∀ x, HasGradientAt F (gradF x) x) :
    StrongConvexOn univ θ F ↔
      ∀ x y : E, F y + ⟪gradF y, x - y⟫_ℝ + θ / 2 * ‖x - y‖ ^ 2 ≤ F x := by
  rw [strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun x _ ↦ (hgrad x).hasFDerivAt.hasFDerivWithinAt)]
  simp [InnerProductSpace.toDual_apply_apply]

end HilbertGradientConvexity

/-! ### 3. Bregman Distance, Descent Lemma, and Two-Step Inertial Bregman Proximal Lemmas -/

section BregmanAndDescent

/-- On a real Hilbert space `E`, if `ϕ : E → ℝ` has gradient `g` at `y`, then
`bregmanDivergence ϕ x y = ϕ x - ϕ y - ⟪g, x - y⟫_ℝ`. -/
theorem bregmanDivergence_eq_inner_grad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ϕ : E → ℝ} {g y : E}
    (hϕ : HasGradientAt ϕ g y) (x : E) :
    bregmanDivergence ϕ x y = ϕ x - ϕ y - ⟪g, x - y⟫_ℝ := by
  rw [hϕ.hasFDerivAt.bregmanDivergence_eq, InnerProductSpace.toDual_apply_apply]

/-- On a real Hilbert space `E`, if `ϕ : E → ℝ` is differentiable at `y`, then
`bregmanDivergence ϕ x y = ϕ x - ϕ y - ⟪gradient ϕ y, x - y⟫_ℝ`. -/
theorem bregmanDivergence_eq_inner_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ϕ : E → ℝ} {y : E}
    (hϕ : DifferentiableAt ℝ ϕ y) (x : E) :
    bregmanDivergence ϕ x y = ϕ x - ϕ y - ⟪gradient ϕ y, x - y⟫_ℝ :=
  bregmanDivergence_eq_inner_grad hϕ.hasGradientAt x

/-- Quadratic lower bound on the Bregman divergence of a `θ`-strongly convex potential `ϕ` on
`Set.univ`: if `ϕ` is differentiable at `y`, then `θ / 2 * ‖x - y‖ ^ 2 ≤ bregmanDivergence ϕ x y`
for every `x : E`. -/
theorem half_mul_norm_sq_le_bregmanDivergence {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ϕ : E → ℝ} {θ : ℝ}
    (hϕ : StrongConvexOn univ θ ϕ) {y : E} (hdiff : DifferentiableAt ℝ ϕ y) (x : E) :
    θ / 2 * ‖x - y‖ ^ 2 ≤ bregmanDivergence ϕ x y :=
  bregmanDivergence_ge_half_mul_norm_sq hϕ (mem_univ x) (mem_univ y) hdiff

end BregmanAndDescent

section DescentAndInertialProx

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Two-sided Lipschitz-gradient descent bound**: if `F : E → ℝ` on a real Hilbert space `E` has
`L`-Lipschitz gradient `gradF` (`∀ x y, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖`), then
`|F y - F x - ⟪y - x, gradF x⟫_ℝ| ≤ L / 2 * ‖x - y‖ ^ 2` for all `x, y : E`. -/
theorem abs_sub_sub_inner_grad_le {F : E → ℝ} {gradF : E → E} {L : ℝ}
    (hgrad : ∀ x, HasGradientAt F (gradF x) x)
    (hL : ∀ x y, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖) (x y : E) :
    |F y - F x - ⟪y - x, gradF x⟫_ℝ| ≤ L / 2 * ‖x - y‖ ^ 2 := by
  have hf' : ∀ z ∈ (univ : Set E),
      HasFDerivWithinAt F (InnerProductSpace.toDual ℝ E (gradF z)) univ z :=
    fun z _ ↦ (hgrad z).hasFDerivAt.hasFDerivWithinAt
  have hL' : ∀ u ∈ (univ : Set E), ∀ v ∈ (univ : Set E),
      ‖InnerProductSpace.toDual ℝ E (gradF u) - InnerProductSpace.toDual ℝ E (gradF v)‖ ≤
        L * ‖u - v‖ := fun u _ v _ ↦ by
    rw [← map_sub, (InnerProductSpace.toDual ℝ E).norm_map]; exact hL u v
  have habs := abs_sub_sub_fderiv_le_of_norm_sub_le convex_univ hf' hL' (mem_univ y) (mem_univ x)
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm (y - x) (gradF x),
    norm_sub_rev y x] at habs
  exact habs

/-- Quadratic upper bound for a function `F : E → ℝ` with `L`-Lipschitz gradient `gradF`:
`F y ≤ F x + ⟪gradF x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2`. -/
theorem le_add_inner_grad_add_half_mul_norm_sq {F : E → ℝ} {gradF : E → E} {L : ℝ}
    (hgrad : ∀ x, HasGradientAt F (gradF x) x)
    (hL : ∀ x y, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖) (x y : E) :
    F y ≤ F x + ⟪gradF x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := by
  have habs := abs_sub_sub_inner_grad_le hgrad hL x y
  rw [real_inner_comm (gradF x) (y - x), norm_sub_rev x y] at habs
  linarith [(abs_le.mp habs).2]

end DescentAndInertialProx

section InertialSubObj

/-- The two-step inertial Bregman proximal subproblem objective
`v ↦ G v + (⟪d, v - x⟫_ℝ + D_ϕ(v, x) + γ * ⟪v, u⟫_ℝ + μ * ⟪v, w⟫_ℝ)` for an extended-real
regularizer `G : E → EReal` and Bregman generator `ϕ : E → ℝ`. -/
noncomputable def inertialBregmanSubObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : E → EReal) (ϕ : E → ℝ) (x d u w : E) (γ μ : ℝ) (v : E) : EReal :=
  G v + ((⟪d, v - x⟫_ℝ + bregmanDivergence ϕ v x + γ * ⟪v, u⟫_ℝ + μ * ⟪v, w⟫_ℝ : ℝ) : EReal)

theorem inertialBregmanSubObj_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : E → EReal) (ϕ : E → ℝ) (x d u w : E) (γ μ : ℝ) :
    inertialBregmanSubObj G ϕ x d u w γ μ = fun v ↦
      G v + ((⟪d, v - x⟫_ℝ + bregmanDivergence ϕ v x +
        γ * ⟪v, u⟫_ℝ + μ * ⟪v, w⟫_ℝ : ℝ) : EReal) := by
  rfl

@[simp, grind =]
theorem inertialBregmanSubObj_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : E → EReal) (ϕ : E → ℝ) (x d u w : E) (γ μ : ℝ) (v : E) :
    inertialBregmanSubObj G ϕ x d u w γ μ v =
      G v + ((⟪d, v - x⟫_ℝ + bregmanDivergence ϕ v x +
        γ * ⟪v, u⟫_ℝ + μ * ⟪v, w⟫_ℝ : ℝ) : EReal) := by
  rfl

private lemma isMinOn_inertialBregmanSubObj_coe {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G ϕ : E → ℝ} {x d u w z : E} {γ μ : ℝ}
    (hmin : IsMinOn
      (fun v ↦ G v + ⟪d, v - x⟫_ℝ + bregmanDivergence ϕ v x + γ * ⟪v, u⟫_ℝ + μ * ⟪v, w⟫_ℝ)
      univ z) :
    IsMinOn (inertialBregmanSubObj (fun v ↦ (G v : EReal)) ϕ x d u w γ μ) univ z := fun v hv ↦ by
  change inertialBregmanSubObj (fun p ↦ (G p : EReal)) ϕ x d u w γ μ z ≤
    inertialBregmanSubObj (fun p ↦ (G p : EReal)) ϕ x d u w γ μ v
  simp only [inertialBregmanSubObj_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hle : G z + ⟪d, z - x⟫_ℝ + bregmanDivergence ϕ z x + γ * ⟪z, u⟫_ℝ + μ * ⟪z, w⟫_ℝ ≤
      G v + ⟪d, v - x⟫_ℝ + bregmanDivergence ϕ v x + γ * ⟪v, u⟫_ℝ + μ * ⟪v, w⟫_ℝ := hmin hv
  linarith

end InertialSubObj

section InertialProxLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Two-step inertial Bregman proximal three-point inequality** (for `G : E → EReal`): if `F` has
`L`-Lipschitz gradient `gradF`, `z` globally minimizes `inertialBregmanSubObj G ϕ x d u w γ μ`, and
`z, y ∈ effDom G`, then `F z + (G z).toReal` is bounded above by `F y + (G y).toReal` plus the
gradient-estimator mismatch, quadratic smoothness terms, Bregman difference, and inertial inner
products. -/
theorem bregman_two_step_prox_le {F : E → ℝ} {gradF : E → E} {L : ℝ} {G : E → EReal} {ϕ : E → ℝ}
    {x d u w z y : E} {γ μ : ℝ}
    (hgrad : ∀ p, HasGradientAt F (gradF p) p)
    (hL : ∀ p q, ‖gradF p - gradF q‖ ≤ L * ‖p - q‖)
    (hz : z ∈ effDom G) (hy : y ∈ effDom G)
    (hmin : IsMinOn (inertialBregmanSubObj G ϕ x d u w γ μ) univ z) :
    F z + (G z).toReal ≤
      F y + (G y).toReal + ⟪gradF x - d, z - y⟫_ℝ + L / 2 * ‖x - y‖ ^ 2 +
        bregmanDivergence ϕ y x + L / 2 * ‖z - x‖ ^ 2 - bregmanDivergence ϕ z x +
        γ * ⟪y - z, u⟫_ℝ + μ * ⟪y - z, w⟫_ℝ := by
  have hFy : F x - F y ≤ ⟪gradF x, x - y⟫_ℝ + L / 2 * ‖x - y‖ ^ 2 := by
    have habs := abs_sub_sub_inner_grad_le hgrad hL x y
    have hinner : ⟪y - x, gradF x⟫_ℝ = -⟪gradF x, x - y⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_right, neg_sub]
    linarith [(abs_le.mp habs).1]
  have hFz := le_add_inner_grad_add_half_mul_norm_sq hgrad hL x z
  have hF_comb : F z ≤ F y + ⟪gradF x, z - y⟫_ℝ + L / 2 * ‖x - y‖ ^ 2 + L / 2 * ‖z - x‖ ^ 2 := by
    have hadd_inner : ⟪gradF x, x - y⟫_ℝ + ⟪gradF x, z - x⟫_ℝ = ⟪gradF x, z - y⟫_ℝ := by
      rw [← inner_add_right, show (x - y) + (z - x) = z - y by abel]
    linarith
  have hmin_y : inertialBregmanSubObj G ϕ x d u w γ μ z ≤
      inertialBregmanSubObj G ϕ x d u w γ μ y := hmin (mem_univ y)
  simp only [inertialBregmanSubObj_apply] at hmin_y
  rw [← EReal.coe_toReal hz.2 hz.1, ← EReal.coe_toReal hy.2 hy.1,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_y
  have hgd : ⟪gradF x - d, z - y⟫_ℝ = ⟪gradF x, z - y⟫_ℝ + (⟪d, y - x⟫_ℝ - ⟪d, z - x⟫_ℝ) := by
    rw [inner_sub_left, ← inner_sub_right]
    have hvec : y - x - (z - x) = -(z - y) := by abel
    rw [hvec, inner_neg_right, sub_eq_add_neg]
  have hγu : γ * ⟪y - z, u⟫_ℝ = γ * ⟪y, u⟫_ℝ - γ * ⟪z, u⟫_ℝ := by rw [inner_sub_left, mul_sub]
  have hμw : μ * ⟪y - z, w⟫_ℝ = μ * ⟪y, w⟫_ℝ - μ * ⟪z, w⟫_ℝ := by rw [inner_sub_left, mul_sub]
  linarith

/-- Real-valued specialization of `bregman_two_step_prox_le` for `G : E → ℝ`. -/
theorem bregman_two_step_prox_real_le {F G : E → ℝ} {gradF : E → E} {L : ℝ} {ϕ : E → ℝ}
    {x d u w z : E} {γ μ : ℝ}
    (hgrad : ∀ p, HasGradientAt F (gradF p) p)
    (hL : ∀ p q, ‖gradF p - gradF q‖ ≤ L * ‖p - q‖)
    (hmin : IsMinOn
      (fun v ↦ G v + ⟪d, v - x⟫_ℝ + bregmanDivergence ϕ v x + γ * ⟪v, u⟫_ℝ + μ * ⟪v, w⟫_ℝ)
      univ z)
    (y : E) :
    F z + G z ≤
      F y + G y + ⟪gradF x - d, z - y⟫_ℝ + L / 2 * ‖x - y‖ ^ 2 +
        bregmanDivergence ϕ y x + L / 2 * ‖z - x‖ ^ 2 - bregmanDivergence ϕ z x +
        γ * ⟪y - z, u⟫_ℝ + μ * ⟪y - z, w⟫_ℝ := by
  simpa using bregman_two_step_prox_le hgrad hL (z := z) (y := y) (by simp) (by simp)
    (isMinOn_inertialBregmanSubObj_coe hmin)

/-- **Limiting-subdifferential Fermat optimality for `inertialBregmanSubObj`**: if `z ∈ effDom G`
globally minimizes `inertialBregmanSubObj G ϕ x d u w γ μ` on `E` and `ϕ` is `C¹` with gradient
`gradϕ` (`∀ p, HasGradientAt ϕ (gradϕ p) p` and `Continuous gradϕ`), then
`InnerProductSpace.toDual ℝ E (-d + gradϕ x - gradϕ z - γ • u - μ • w) ∈ limitingSubdiff G z`. -/
theorem toDual_mem_limitingSubdiff_of_isMinOn_inertialBregmanSubObj {G : E → EReal} {ϕ : E → ℝ}
    {gradϕ : E → E} {x d u w z : E} {γ μ : ℝ}
    (hz : z ∈ effDom G)
    (hmin : IsMinOn (inertialBregmanSubObj G ϕ x d u w γ μ) univ z)
    (hϕ : ∀ p, HasGradientAt ϕ (gradϕ p) p)
    (hcont : Continuous gradϕ) :
    InnerProductSpace.toDual ℝ E (-d + gradϕ x - gradϕ z - γ • u - μ • w) ∈
      VariationalAnalysis.limitingSubdiff G z := by
  let q : E → ℝ := fun v ↦
    ⟪d, v - x⟫_ℝ + bregmanDivergence ϕ v x + γ * ⟪v, u⟫_ℝ + μ * ⟪v, w⟫_ℝ
  let qGrad : E → E := fun p ↦ d + gradϕ p - gradϕ x + γ • u + μ • w
  have hq_eq : ∀ v : E, q v =
      ϕ v + (InnerProductSpace.toDual ℝ E (d - gradϕ x + γ • u + μ • w)) v +
        (-⟪d, x⟫_ℝ - ϕ x + ⟪gradϕ x, x⟫_ℝ) := fun v ↦ by
    dsimp only [q]
    rw [bregmanDivergence_eq_inner_grad (hϕ x) v, InnerProductSpace.toDual_apply_apply]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_sub_right]
    rw [real_inner_comm u v, real_inner_comm w v]
    ring
  have hq_fderiv : ∀ p : E, HasFDerivAt q (InnerProductSpace.toDual ℝ E (qGrad p)) p := fun p ↦ by
    have h1 := ((hϕ p).hasFDerivAt.fun_add
      (InnerProductSpace.toDual ℝ E (d - gradϕ x + γ • u + μ • w)).hasFDerivAt).add_const
      (-⟪d, x⟫_ℝ - ϕ x + ⟪gradϕ x, x⟫_ℝ)
    have hfun : (fun v ↦ ϕ v +
        (InnerProductSpace.toDual ℝ E (d - gradϕ x + γ • u + μ • w)) v +
        (-⟪d, x⟫_ℝ - ϕ x + ⟪gradϕ x, x⟫_ℝ)) = q := funext fun v ↦ (hq_eq v).symm
    have hclm : InnerProductSpace.toDual ℝ E (gradϕ p) +
        InnerProductSpace.toDual ℝ E (d - gradϕ x + γ • u + μ • w) =
        InnerProductSpace.toDual ℝ E (qGrad p) := by
      rw [← map_add]; congr 1; dsimp only [qGrad]; abel
    rwa [hfun, hclm] at h1
  have hq_cont_fderiv : ContinuousAt (fderiv ℝ q) z := by
    have hfderiv_eq : fderiv ℝ q = fun p ↦ InnerProductSpace.toDual ℝ E (qGrad p) :=
      funext fun p ↦ (hq_fderiv p).fderiv
    rw [hfderiv_eq]
    have hcont_grad : Continuous qGrad := by dsimp only [qGrad]; fun_prop
    exact ((InnerProductSpace.toDual ℝ E).continuous.comp hcont_grad).continuousAt
  have h0_mem : (0 : E →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (fun v ↦ G v + (q v : EReal)) z :=
    VariationalAnalysis.zero_mem_limitingSubdiff_of_isMinOn
      (EReal.add_ne_bot_iff.mpr ⟨hz.1, EReal.coe_ne_bot _⟩)
      (EReal.add_ne_top hz.2 (EReal.coe_ne_top _)) Filter.univ_mem hmin
  have hsub := (VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt (hq_fderiv z)
    (Eventually.of_forall fun p ↦ (hq_fderiv p).differentiableAt) hq_cont_fderiv).mp h0_mem
  have hvec : (0 : E →L[ℝ] ℝ) - InnerProductSpace.toDual ℝ E (qGrad z) =
      InnerProductSpace.toDual ℝ E (-d + gradϕ x - gradϕ z - γ • u - μ • w) := by
    rw [zero_sub, ← map_neg]; congr 1; dsimp only [qGrad]; abel
  rwa [hvec] at hsub

/-- **Sufficient decrease property for two-step inertial Bregman proximal steps** (for
`G : E → EReal`): if `F` has `L`-Lipschitz gradient (`0 < L`), `ϕ` is `θ`-strongly convex on
`Set.univ` and differentiable at `x`, `z ∈ effDom G` minimizes
`inertialBregmanSubObj G ϕ x d u w γ μ`, `x ∈ effDom G`, and `0 < lam`, then
`F z + (G z).toReal ≤ F x + (G x).toReal + 1 / (2 * L * lam) * ‖d - gradF x‖ ^ 2 +
  (L * (lam + 1) - θ) / 2 * ‖x - z‖ ^ 2 + γ * ⟪x - z, u⟫_ℝ + μ * ⟪x - z, w⟫_ℝ`. -/
theorem bregman_sufficient_decrease {F : E → ℝ} {gradF : E → E} {L θ lam : ℝ} {G : E → EReal}
    {ϕ : E → ℝ} {x d u w z : E} {γ μ : ℝ}
    (hgrad : ∀ p, HasGradientAt F (gradF p) p)
    (hL : ∀ p q, ‖gradF p - gradF q‖ ≤ L * ‖p - q‖)
    (hL_pos : 0 < L) (hlam_pos : 0 < lam)
    (hϕ : StrongConvexOn univ θ ϕ) (hdiff : DifferentiableAt ℝ ϕ x)
    (hz : z ∈ effDom G) (hx : x ∈ effDom G)
    (hmin : IsMinOn (inertialBregmanSubObj G ϕ x d u w γ μ) univ z) :
    F z + (G z).toReal ≤
      F x + (G x).toReal + 1 / (2 * L * lam) * ‖d - gradF x‖ ^ 2 +
        (L * (lam + 1) - θ) / 2 * ‖x - z‖ ^ 2 +
        γ * ⟪x - z, u⟫_ℝ + μ * ⟪x - z, w⟫_ℝ := by
  have hprox := bregman_two_step_prox_le hgrad hL hz hx hmin
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, bregmanDivergence_self] at hprox
  have hbreg : θ / 2 * ‖x - z‖ ^ 2 ≤ bregmanDivergence ϕ z x := by
    rw [norm_sub_rev x z]
    exact bregmanDivergence_ge_half_mul_norm_sq hϕ (mem_univ z) (mem_univ x) hdiff
  have hyoung : ⟪gradF x - d, z - x⟫_ℝ ≤
      1 / (2 * L * lam) * ‖d - gradF x‖ ^ 2 + (L * lam / 2) * ‖x - z‖ ^ 2 := by
    have hcs : ⟪gradF x - d, z - x⟫_ℝ ≤ ‖d - gradF x‖ * ‖x - z‖ :=
      (real_inner_le_norm (gradF x - d) (z - x)).trans_eq
        (by rw [norm_sub_rev (gradF x) d, norm_sub_rev z x])
    have h2Llam : 0 < 2 * L * lam := by positivity
    have hsq : ‖d - gradF x‖ * ‖x - z‖ ≤
        1 / (2 * L * lam) * ‖d - gradF x‖ ^ 2 + (L * lam / 2) * ‖x - z‖ ^ 2 := by
      have hrhs_eq :
          1 / (2 * L * lam) * ‖d - gradF x‖ ^ 2 + (L * lam / 2) * ‖x - z‖ ^ 2 =
            (‖d - gradF x‖ ^ 2 + (L * lam) ^ 2 * ‖x - z‖ ^ 2) / (2 * L * lam) := by
        have hL0 : L ≠ 0 := hL_pos.ne'
        have hlam0 : lam ≠ 0 := hlam_pos.ne'
        field_simp
      rw [hrhs_eq, le_div_iff₀ h2Llam]
      nlinarith [sq_nonneg (‖d - gradF x‖ - L * lam * ‖x - z‖)]
    exact hcs.trans hsq
  rw [norm_sub_rev z x] at hprox
  linarith

/-- Real-valued specialization of `bregman_sufficient_decrease` for `G : E → ℝ`. -/
theorem bregman_sufficient_decrease_real {F G : E → ℝ} {gradF : E → E} {L θ lam : ℝ}
    {ϕ : E → ℝ} {x d u w z : E} {γ μ : ℝ}
    (hgrad : ∀ p, HasGradientAt F (gradF p) p)
    (hL : ∀ p q, ‖gradF p - gradF q‖ ≤ L * ‖p - q‖)
    (hL_pos : 0 < L) (hlam_pos : 0 < lam)
    (hϕ : StrongConvexOn univ θ ϕ) (hdiff : DifferentiableAt ℝ ϕ x)
    (hmin : IsMinOn
      (fun v ↦ G v + ⟪d, v - x⟫_ℝ + bregmanDivergence ϕ v x + γ * ⟪v, u⟫_ℝ + μ * ⟪v, w⟫_ℝ)
      univ z) :
    F z + G z ≤
      F x + G x + 1 / (2 * L * lam) * ‖d - gradF x‖ ^ 2 +
        (L * (lam + 1) - θ) / 2 * ‖x - z‖ ^ 2 +
        γ * ⟪x - z, u⟫_ℝ + μ * ⟪x - z, w⟫_ℝ := by
  simpa using bregman_sufficient_decrease hgrad hL hL_pos hlam_pos hϕ hdiff
    (z := z) (x := x) (by simp) (by simp) (isMinOn_inertialBregmanSubObj_coe hmin)

end InertialProxLemmas

end Papers.arxiv_2307_05287
