module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Felix Weiß, "An Exact
   Penalty Approach for General $ \ell_0 $-Sparse Optimization Problems", arXiv:2312.15706,
   https://arxiv.org/abs/2312.15706. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff

/-!
# Mathematical Background for $\ell_0$-Sparse Optimization

Formalization of the variational-analysis background (Section 2) from Christian Kanzow and
Felix Weiß, *An Exact Penalty Approach for General $\ell_0$-Sparse Optimization Problems*
(`arXiv:2312.15706`):

1. **M-stationarity and S-stationarity**: `IsMStationary` and `IsSStationary`, with
   definitional/membership APIs, pointwise set-sum characterizations, and the implication
   `IsSStationary.isMStationary`.
2. **Subdifferential sum rules and composite stationarity**: exact Fréchet subdifferential sum rule
   for a `DifferentiableAt` perturbation (`frechetSubdiff_add_of_differentiableAt`), exact limiting
   subdifferential sum rule for a `ContDiffAt ℝ 1` perturbation
   (`limitingSubdiff_add_of_contDiffAt`), and composite S- and M-stationarity equivalences.
3. **Subdifferentials of the $\ell_0$-penalty functional**: `l0PenaltyEReal ρ x = ρ * ‖x‖₀`, its
   lower semicontinuity for `0 < ρ` (`lowerSemicontinuous_l0PenaltyEReal`), exact coincidence of
   its Fréchet and limiting subdifferentials (`mem_frechetSubdiff_l0PenaltyEReal_iff`,
   `mem_limitingSubdiff_l0PenaltyEReal_iff`, `frechetSubdiff_l0PenaltyEReal_eq_limitingSubdiff`),
   Euclidean Riesz dual characterizations (`mem_frechetSubdiff_l0PenaltyEReal_toDual_iff`,
   `mem_limitingSubdiff_l0PenaltyEReal_toDual_iff`), and `Fin 2` non-vacuity and `0 < ρ` sharpness
   witnesses.

## Main declarations

- `IsMStationary`, `IsSStationary`, `IsSStationary.isMStationary`,
  `isSStationary_iff_zero_mem_add`, `isMStationary_iff_zero_mem_add_of_isClosed`.
- `frechetSubdiff_add_of_differentiableAt`, `limitingSubdiff_add_of_contDiffAt`,
  `isSStationary_add_iff_of_differentiableAt`, `isMStationary_add_iff_of_contDiffAt`.
- `l0PenaltyEReal`, `lowerSemicontinuous_l0PenaltyEReal`,
  `mem_frechetSubdiff_l0PenaltyEReal_iff`, `mem_limitingSubdiff_l0PenaltyEReal_iff`,
  `frechetSubdiff_l0PenaltyEReal_eq_limitingSubdiff`,
  `mem_frechetSubdiff_l0PenaltyEReal_toDual_iff`,
  `mem_limitingSubdiff_l0PenaltyEReal_toDual_iff`,
  `exists_fin_two_l0PenaltyEReal_subdiff_witness`, `exists_fin_two_stationarity_witness`.

## Source correspondence

Anchored to `main_penalty.tex` (`\label{Sec:Background}`,
`arXiv:2312.15706`):

- `\label{Def:Stationarity}`, `\eqref{Eq:OptStationary}`: `IsMStationary`, `isMStationary_def`,
  `isMStationary_iff`, `IsSStationary`, `isSStationary_def`, `isSStationary_iff`,
  `IsSStationary.isMStationary`, `isSStationary_iff_zero_mem_add`,
  `isMStationary_iff_mem_and_zero_mem_add`, `isMStationary_iff_zero_mem_add_of_mem`,
  `isMStationary_iff_zero_mem_add_of_isClosed`.
- `\label{Thm:SumRule}`, `\eqref{Eq:CompOpt}`: `frechetSubdiff_add_of_differentiableAt`,
  `mem_frechetSubdiff_add_iff_of_differentiableAt`, `limitingSubdiff_add_of_contDiffAt`,
  `mem_limitingSubdiff_add_iff_of_contDiffAt`, `isSStationary_add_iff_of_differentiableAt`,
  `isSStationary_add_iff_zero_mem_add_of_differentiableAt`,
  `isMStationary_add_iff_of_contDiffAt`,
  `isMStationary_add_iff_zero_mem_add_of_contDiffAt_of_mem`,
  `isMStationary_add_iff_zero_mem_add_of_contDiffAt`.
- `\label{Lem:Subdiff}`: `l0PenaltyEReal`, `l0PenaltyEReal_def`, `l0PenaltyEReal_apply`,
  `lowerSemicontinuous_l0PenaltyEReal_of_nonneg`, `lowerSemicontinuous_l0PenaltyEReal`,
  `mem_frechetSubdiff_l0PenaltyEReal_iff`, `mem_limitingSubdiff_l0PenaltyEReal_iff`,
  `frechetSubdiff_l0PenaltyEReal_eq_limitingSubdiff`,
  `mem_frechetSubdiff_l0PenaltyEReal_toDual_iff`,
  `mem_limitingSubdiff_l0PenaltyEReal_toDual_iff`,
  `isSStationary_add_l0PenaltyEReal_iff_of_differentiableAt`,
  `isMStationary_add_l0PenaltyEReal_iff_of_contDiffAt`,
  `exists_fin_two_l0PenaltyEReal_subdiff_witness`,
  `exists_fin_two_stationarity_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2312_15706

/-! ### 1. M-Stationarity and S-Stationarity -/

section Stationarity

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point `x : E` is *M-stationary* (Mordukhovich stationary) for minimizing `ψ : E → EReal`
over `X : Set E` if `x ∈ X` and there exists a limiting subgradient `ξ ∈ limitingSubdiff ψ x`
with `-ξ ∈ limitingNormalCone X x`. -/
def IsMStationary (ψ : E → EReal) (X : Set E) (x : E) : Prop :=
  x ∈ X ∧ ∃ ξ ∈ VariationalAnalysis.limitingSubdiff ψ x,
    -ξ ∈ VariationalAnalysis.limitingNormalCone X x

/-- Definitional unfolding of `IsMStationary`. -/
theorem isMStationary_def (ψ : E → EReal) (X : Set E) (x : E) :
    IsMStationary ψ X x =
      (x ∈ X ∧ ∃ ξ ∈ VariationalAnalysis.limitingSubdiff ψ x,
        -ξ ∈ VariationalAnalysis.limitingNormalCone X x) := rfl

/-- Logical characterization of `IsMStationary`. -/
@[simp, grind =]
theorem isMStationary_iff {ψ : E → EReal} {X : Set E} {x : E} :
    IsMStationary ψ X x ↔
      x ∈ X ∧ ∃ ξ ∈ VariationalAnalysis.limitingSubdiff ψ x,
        -ξ ∈ VariationalAnalysis.limitingNormalCone X x := Iff.rfl

/-- A point `x : E` is *S-stationary* (strongly stationary) for minimizing `ψ : E → EReal` over
`X : Set E` if `x ∈ X` and there exists a Fréchet subgradient `ξ ∈ frechetSubdiff ψ x` with
`-ξ ∈ frechetNormalCone X x`. -/
def IsSStationary (ψ : E → EReal) (X : Set E) (x : E) : Prop :=
  x ∈ X ∧ ∃ ξ ∈ VariationalAnalysis.frechetSubdiff ψ x,
    -ξ ∈ VariationalAnalysis.frechetNormalCone X x

/-- Definitional unfolding of `IsSStationary`. -/
theorem isSStationary_def (ψ : E → EReal) (X : Set E) (x : E) :
    IsSStationary ψ X x =
      (x ∈ X ∧ ∃ ξ ∈ VariationalAnalysis.frechetSubdiff ψ x,
        -ξ ∈ VariationalAnalysis.frechetNormalCone X x) := rfl

/-- Logical characterization of `IsSStationary`. -/
@[simp, grind =]
theorem isSStationary_iff {ψ : E → EReal} {X : Set E} {x : E} :
    IsSStationary ψ X x ↔
      x ∈ X ∧ ∃ ξ ∈ VariationalAnalysis.frechetSubdiff ψ x,
        -ξ ∈ VariationalAnalysis.frechetNormalCone X x := Iff.rfl

/-- Any S-stationary point belongs to the feasible set `X`. -/
theorem IsSStationary.mem {ψ : E → EReal} {X : Set E} {x : E} (h : IsSStationary ψ X x) :
    x ∈ X := h.1

/-- Any M-stationary point belongs to the feasible set `X`. -/
theorem IsMStationary.mem {ψ : E → EReal} {X : Set E} {x : E} (h : IsMStationary ψ X x) :
    x ∈ X := h.1

/-- Every S-stationary point is M-stationary, since `frechetSubdiff ⊆ limitingSubdiff` and
`frechetNormalCone ⊆ limitingNormalCone`. -/
theorem IsSStationary.isMStationary {ψ : E → EReal} {X : Set E} {x : E}
    (h : IsSStationary ψ X x) : IsMStationary ψ X x := by
  rcases h with ⟨hx, ξ, hξ, hN⟩
  exact ⟨hx, ξ, VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff ψ x hξ,
    VariationalAnalysis.frechetNormalCone_subset_limitingNormalCone X x hN⟩

/-- Pointwise set-sum characterization of S-stationarity:
`IsSStationary ψ X x` if and only if `0 ∈ frechetSubdiff ψ x + frechetNormalCone X x`. -/
theorem isSStationary_iff_zero_mem_add {ψ : E → EReal} {X : Set E} {x : E} :
    IsSStationary ψ X x ↔
      (0 : E →L[ℝ] ℝ) ∈
        VariationalAnalysis.frechetSubdiff ψ x + VariationalAnalysis.frechetNormalCone X x := by
  rw [isSStationary_iff, Set.mem_add]
  constructor
  · rintro ⟨_, ξ, hξ, hη⟩
    exact ⟨ξ, hξ, -ξ, hη, add_neg_cancel ξ⟩
  · rintro ⟨ξ, hξ, η, hη, hsum⟩
    have hη_eq : η = -ξ := eq_neg_of_add_eq_zero_right hsum
    exact ⟨hη.1, ξ, hξ, hη_eq ▸ hη⟩

/-- Set-sum characterization of M-stationarity together with feasibility `x ∈ X`. -/
theorem isMStationary_iff_mem_and_zero_mem_add {ψ : E → EReal} {X : Set E} {x : E} :
    IsMStationary ψ X x ↔
      x ∈ X ∧ (0 : E →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff ψ x + VariationalAnalysis.limitingNormalCone X x := by
  rw [isMStationary_iff, Set.mem_add]
  refine and_congr_right' ?_
  constructor
  · rintro ⟨ξ, hξ, hη⟩
    exact ⟨ξ, hξ, -ξ, hη, add_neg_cancel ξ⟩
  · rintro ⟨ξ, hξ, η, hη, hsum⟩
    exact ⟨ξ, hξ, (eq_neg_of_add_eq_zero_right hsum) ▸ hη⟩

/-- Pointwise set-sum characterization of M-stationarity at a feasible point `x ∈ X`. -/
theorem isMStationary_iff_zero_mem_add_of_mem {ψ : E → EReal} {X : Set E} {x : E}
    (hx : x ∈ X) :
    IsMStationary ψ X x ↔
      (0 : E →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff ψ x + VariationalAnalysis.limitingNormalCone X x := by
  rw [isMStationary_iff_mem_and_zero_mem_add, and_iff_right hx]

/-- Pointwise set-sum characterization of M-stationarity when `X` is closed. -/
theorem isMStationary_iff_zero_mem_add_of_isClosed {ψ : E → EReal} {X : Set E} {x : E}
    (hX : IsClosed X) :
    IsMStationary ψ X x ↔
      (0 : E →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff ψ x + VariationalAnalysis.limitingNormalCone X x := by
  rw [isMStationary_iff_mem_and_zero_mem_add]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases Set.mem_add.1 h with ⟨_, _, η, hη, _⟩
  exact VariationalAnalysis.mem_of_isClosed_of_nonempty_limitingNormalCone hX ⟨η, hη⟩

/-- An S-stationary point satisfies `0 ∈ frechetSubdiff ψ x + frechetNormalCone X x`. -/
theorem IsSStationary.zero_mem_add {ψ : E → EReal} {X : Set E} {x : E}
    (h : IsSStationary ψ X x) :
    (0 : E →L[ℝ] ℝ) ∈
      VariationalAnalysis.frechetSubdiff ψ x + VariationalAnalysis.frechetNormalCone X x :=
  isSStationary_iff_zero_mem_add.1 h

/-- An M-stationary point satisfies `0 ∈ limitingSubdiff ψ x + limitingNormalCone X x`. -/
theorem IsMStationary.zero_mem_add {ψ : E → EReal} {X : Set E} {x : E}
    (h : IsMStationary ψ X x) :
    (0 : E →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff ψ x + VariationalAnalysis.limitingNormalCone X x :=
  (isMStationary_iff_mem_and_zero_mem_add.1 h).2

end Stationarity

/-! ### 2. Subdifferential Sum Rules and Composite Stationarity -/

section FrechetSumRule

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Membership version of the Fréchet subdifferential sum rule for `(f · : EReal) + φ ·` when `f`
is Fréchet differentiable at `x`. -/
theorem mem_frechetSubdiff_add_iff_of_differentiableAt {f : E → ℝ} {φ : E → EReal} {x : E}
    {η : E →L[ℝ] ℝ} (hf : DifferentiableAt ℝ f x) :
    η ∈ VariationalAnalysis.frechetSubdiff (fun y ↦ (f y : EReal) + φ y) x ↔
      η - fderiv ℝ f x ∈ VariationalAnalysis.frechetSubdiff φ x := by
  have hfun : (fun y ↦ (f y : EReal) + φ y) = fun y ↦ φ y + (f y : EReal) :=
    funext fun y ↦ add_comm _ _
  rw [hfun]
  exact VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hf.hasFDerivAt

/-- Fréchet subdifferential sum rule: if `f : E → ℝ` is differentiable at `x`, then
`frechetSubdiff (fun y ↦ (f y : EReal) + φ y) x` is the translate of `frechetSubdiff φ x` by
`fderiv ℝ f x`. -/
theorem frechetSubdiff_add_of_differentiableAt {f : E → ℝ} {φ : E → EReal} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    VariationalAnalysis.frechetSubdiff (fun y ↦ (f y : EReal) + φ y) x =
      (fun ξ ↦ fderiv ℝ f x + ξ) '' VariationalAnalysis.frechetSubdiff φ x := by
  ext η
  rw [mem_frechetSubdiff_add_iff_of_differentiableAt hf, Set.mem_image]
  exact ⟨fun h ↦ ⟨η - fderiv ℝ f x, h, add_sub_cancel _ _⟩,
    by rintro ⟨ξ, hξ, rfl⟩; simpa [add_sub_cancel_left] using hξ⟩

/-- Composite S-stationarity characterization for minimizing `(f · : EReal) + φ ·` over `X` when
`f` is differentiable at `x`. -/
theorem isSStationary_add_iff_of_differentiableAt {f : E → ℝ} {φ : E → EReal} {X : Set E}
    {x : E} (hf : DifferentiableAt ℝ f x) :
    IsSStationary (fun y ↦ (f y : EReal) + φ y) X x ↔
      x ∈ X ∧ ∃ ξ ∈ VariationalAnalysis.frechetSubdiff φ x,
        -(fderiv ℝ f x + ξ) ∈ VariationalAnalysis.frechetNormalCone X x := by
  rw [isSStationary_iff, frechetSubdiff_add_of_differentiableAt hf]
  exact and_congr_right' ⟨fun ⟨_, ⟨ξ, hξ, rfl⟩, hN⟩ ↦ ⟨ξ, hξ, hN⟩,
    fun ⟨ξ, hξ, hN⟩ ↦ ⟨fderiv ℝ f x + ξ, ⟨ξ, hξ, rfl⟩, hN⟩⟩

private lemma set_add_singleton_eq_image {α : Type*} [Add α] (a : α) (S : Set α) :
    {a} + S = (fun ξ ↦ a + ξ) '' S := by
  ext η; simp

/-- Pointwise set-sum characterization of S-stationarity for the composite problem
`min (f y : EReal) + φ y` subject to `y ∈ X` when `f` is differentiable at `x`. -/
theorem isSStationary_add_iff_zero_mem_add_of_differentiableAt {f : E → ℝ} {φ : E → EReal}
    {X : Set E} {x : E} (hf : DifferentiableAt ℝ f x) :
    IsSStationary (fun y ↦ (f y : EReal) + φ y) X x ↔
      (0 : E →L[ℝ] ℝ) ∈
        {fderiv ℝ f x} + VariationalAnalysis.frechetSubdiff φ x +
          VariationalAnalysis.frechetNormalCone X x := by
  rw [isSStationary_iff_zero_mem_add, frechetSubdiff_add_of_differentiableAt hf,
    set_add_singleton_eq_image]

end FrechetSumRule

section LimitingSumRule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Membership version of the limiting subdifferential sum rule for `(f · : EReal) + φ ·` when `f`
is `C¹` at `x`. -/
theorem mem_limitingSubdiff_add_iff_of_contDiffAt {f : E → ℝ} {φ : E → EReal} {x : E}
    {η : E →L[ℝ] ℝ} (hf : ContDiffAt ℝ 1 f x) :
    η ∈ VariationalAnalysis.limitingSubdiff (fun y ↦ (f y : EReal) + φ y) x ↔
      η - fderiv ℝ f x ∈ VariationalAnalysis.limitingSubdiff φ x := by
  have hfun : (fun y ↦ (f y : EReal) + φ y) = fun y ↦ φ y + (f y : EReal) :=
    funext fun y ↦ add_comm _ _
  rw [hfun]
  exact VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hf

/-- Limiting subdifferential sum rule: if `f : E → ℝ` is `C¹` at `x`, then
`limitingSubdiff (fun y ↦ (f y : EReal) + φ y) x` is the translate of `limitingSubdiff φ x` by
`fderiv ℝ f x`. -/
theorem limitingSubdiff_add_of_contDiffAt {f : E → ℝ} {φ : E → EReal} {x : E}
    (hf : ContDiffAt ℝ 1 f x) :
    VariationalAnalysis.limitingSubdiff (fun y ↦ (f y : EReal) + φ y) x =
      (fun ξ ↦ fderiv ℝ f x + ξ) '' VariationalAnalysis.limitingSubdiff φ x := by
  ext η
  rw [mem_limitingSubdiff_add_iff_of_contDiffAt hf, Set.mem_image]
  exact ⟨fun h ↦ ⟨η - fderiv ℝ f x, h, add_sub_cancel _ _⟩,
    by rintro ⟨ξ, hξ, rfl⟩; simpa [add_sub_cancel_left] using hξ⟩

/-- Composite M-stationarity characterization for minimizing `(f · : EReal) + φ ·` over `X` when
`f` is `C¹` at `x`. -/
theorem isMStationary_add_iff_of_contDiffAt {f : E → ℝ} {φ : E → EReal} {X : Set E} {x : E}
    (hf : ContDiffAt ℝ 1 f x) :
    IsMStationary (fun y ↦ (f y : EReal) + φ y) X x ↔
      x ∈ X ∧ ∃ ξ ∈ VariationalAnalysis.limitingSubdiff φ x,
        -(fderiv ℝ f x + ξ) ∈ VariationalAnalysis.limitingNormalCone X x := by
  rw [isMStationary_iff, limitingSubdiff_add_of_contDiffAt hf]
  exact and_congr_right' ⟨fun ⟨_, ⟨ξ, hξ, rfl⟩, hN⟩ ↦ ⟨ξ, hξ, hN⟩,
    fun ⟨ξ, hξ, hN⟩ ↦ ⟨fderiv ℝ f x + ξ, ⟨ξ, hξ, rfl⟩, hN⟩⟩

/-- Pointwise set-sum characterization of M-stationarity for the composite problem
`min (f y : EReal) + φ y` subject to `y ∈ X` at a feasible point `x ∈ X` when `f` is `C¹` at
`x`. -/
theorem isMStationary_add_iff_zero_mem_add_of_contDiffAt_of_mem {f : E → ℝ} {φ : E → EReal}
    {X : Set E} {x : E} (hx : x ∈ X) (hf : ContDiffAt ℝ 1 f x) :
    IsMStationary (fun y ↦ (f y : EReal) + φ y) X x ↔
      (0 : E →L[ℝ] ℝ) ∈
        {fderiv ℝ f x} + VariationalAnalysis.limitingSubdiff φ x +
          VariationalAnalysis.limitingNormalCone X x := by
  rw [isMStationary_iff_zero_mem_add_of_mem hx, limitingSubdiff_add_of_contDiffAt hf,
    set_add_singleton_eq_image]

/-- Pointwise set-sum characterization of M-stationarity for the composite problem
`min (f y : EReal) + φ y` subject to `y ∈ X` when `X` is closed and `f` is `C¹` at `x`. -/
theorem isMStationary_add_iff_zero_mem_add_of_contDiffAt {f : E → ℝ} {φ : E → EReal}
    {X : Set E} {x : E} (hX : IsClosed X) (hf : ContDiffAt ℝ 1 f x) :
    IsMStationary (fun y ↦ (f y : EReal) + φ y) X x ↔
      (0 : E →L[ℝ] ℝ) ∈
        {fderiv ℝ f x} + VariationalAnalysis.limitingSubdiff φ x +
          VariationalAnalysis.limitingNormalCone X x := by
  rw [isMStationary_iff_zero_mem_add_of_isClosed hX, limitingSubdiff_add_of_contDiffAt hf,
    set_add_singleton_eq_image]

end LimitingSumRule

/-! ### 3. Fréchet and Limiting Subdifferentials of the $\ell_0$-Penalty Functional -/

section L0Subdiff

/-- The extended-real $\ell_0$-penalty functional `x ↦ (ρ * ‖x‖₀ : EReal)` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def l0PenaltyEReal {n : ℕ} (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((ρ * (EuclideanSpace.l0Norm x : ℝ) : ℝ) : EReal)

/-- Definitional unfolding of `l0PenaltyEReal`. -/
theorem l0PenaltyEReal_def {n : ℕ} (ρ : ℝ) :
    (l0PenaltyEReal ρ : EuclideanSpace ℝ (Fin n) → EReal) =
      fun x ↦ ((ρ * (EuclideanSpace.l0Norm x : ℝ) : ℝ) : EReal) := rfl

/-- Pointwise evaluation formula for `l0PenaltyEReal`. -/
@[grind =]
theorem l0PenaltyEReal_apply {n : ℕ} (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l0PenaltyEReal ρ x = ((ρ * (EuclideanSpace.l0Norm x : ℝ) : ℝ) : EReal) := rfl

/-- `l0PenaltyEReal ρ x` is never `⊥`. -/
@[simp]
theorem l0PenaltyEReal_ne_bot {n : ℕ} (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l0PenaltyEReal ρ x ≠ ⊥ := EReal.coe_ne_bot _

/-- `l0PenaltyEReal ρ x` is never `⊤`. -/
@[simp]
theorem l0PenaltyEReal_ne_top {n : ℕ} (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l0PenaltyEReal ρ x ≠ ⊤ := EReal.coe_ne_top _

@[simp, grind =]
theorem l0PenaltyEReal_toReal {n : ℕ} (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (l0PenaltyEReal ρ x).toReal = ρ * (EuclideanSpace.l0Norm x : ℝ) := EReal.toReal_coe _

@[simp, grind =]
theorem l0PenaltyEReal_zero {n : ℕ} (ρ : ℝ) : l0PenaltyEReal (n := n) ρ 0 = 0 := by
  simp [l0PenaltyEReal_apply]

/-- When `0 ≤ ρ`, `l0PenaltyEReal ρ` is everywhere nonnegative. -/
theorem l0PenaltyEReal_nonneg {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (x : EuclideanSpace ℝ (Fin n)) :
    (0 : EReal) ≤ l0PenaltyEReal ρ x := by
  rw [l0PenaltyEReal_apply]
  exact EReal.coe_nonneg.2 (mul_nonneg hρ (Nat.cast_nonneg _))

private lemma eventually_support_subset_nhds {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᶠ y : EuclideanSpace ℝ (Fin n) in 𝓝 x, ∀ i : Fin n, x i ≠ 0 → y i ≠ 0 := by
  rw [eventually_all]
  intro i
  by_cases hxi : x i = 0
  · exact Eventually.of_forall fun _ hne ↦ False.elim (hne hxi)
  · have hcont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) x :=
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).continuousAt
    exact (hcont.tendsto.eventually_ne hxi).mono fun _ hy _ ↦ hy

private lemma l0Norm_le_of_support_subset {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hsub : ∀ i : Fin n, x i ≠ 0 → y i ≠ 0) :
    EuclideanSpace.l0Norm x ≤ EuclideanSpace.l0Norm y := by
  classical
  rw [EuclideanSpace.l0Norm_def, EuclideanSpace.l0Norm_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hsub i hi

private lemma l0Norm_lt_of_support_ssubset {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hsub : ∀ i : Fin n, x i ≠ 0 → y i ≠ 0) {i₀ : Fin n} (hx0 : x i₀ = 0) (hy0 : y i₀ ≠ 0) :
    EuclideanSpace.l0Norm x < EuclideanSpace.l0Norm y := by
  classical
  rw [EuclideanSpace.l0Norm_def, EuclideanSpace.l0Norm_def]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hsub i hi
  · have hi₀ : i₀ ∈ Finset.univ.filter (fun i : Fin n ↦ y i ≠ 0) := by simp [hy0]
    rw [← heq] at hi₀; simp [hx0] at hi₀

private lemma l0Norm_eq_of_support_iff {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hiff : ∀ i : Fin n, x i ≠ 0 ↔ y i ≠ 0) :
    EuclideanSpace.l0Norm x = EuclideanSpace.l0Norm y :=
  le_antisymm (l0Norm_le_of_support_subset fun i hi ↦ (hiff i).1 hi)
    (l0Norm_le_of_support_subset fun i hi ↦ (hiff i).2 hi)

/-- For any `0 ≤ ρ`, `l0PenaltyEReal ρ` is lower semicontinuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem lowerSemicontinuous_l0PenaltyEReal_of_nonneg {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    LowerSemicontinuous (l0PenaltyEReal (n := n) ρ) := by
  intro x b hb
  filter_upwards [eventually_support_subset_nhds x] with y hy
  refine hb.trans_le ?_
  rw [l0PenaltyEReal_apply, l0PenaltyEReal_apply, EReal.coe_le_coe_iff]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (l0Norm_le_of_support_subset hy)) hρ

/-- For any `0 < ρ`, `l0PenaltyEReal ρ` is lower semicontinuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem lowerSemicontinuous_l0PenaltyEReal {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    LowerSemicontinuous (l0PenaltyEReal (n := n) ρ) :=
  lowerSemicontinuous_l0PenaltyEReal_of_nonneg hρ.le

private lemma eucl_sum_single_decomp {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [Pi.single_apply]

private lemma apply_single_eq_zero_of_mem_frechetSubdiff_l0PenaltyEReal {n : ℕ} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin n))}
    (hξ : ξ ∈ VariationalAnalysis.frechetSubdiff (l0PenaltyEReal ρ) x)
    {i : Fin n} (hxi : x i ≠ 0) :
    ξ (EuclideanSpace.single i 1) = 0 := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hle : ∀ s : ℝ, s = 1 ∨ s = -1 → s * ξ e ≤ 0 := by
    intro s hs
    have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := (VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos.1 hξ).2.2 ε hε
    let t : ℝ := min (|x i| / 2) (δ / 2)
    have hxi_pos : 0 < |x i| := abs_pos.2 hxi
    have ht_pos : 0 < t := lt_min (half_pos hxi_pos) (half_pos hδ)
    let y : EuclideanSpace ℝ (Fin n) := x + (t * s) • e
    have hyx_norm : ‖(t * s) • e‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos, habs_s, mul_one,
        he_norm, mul_one]
    have hy_lt : ‖y - x‖ < δ := by
      rw [show y - x = (t * s) • e from add_sub_cancel_left x _, hyx_norm]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hsupp : ∀ j : Fin n, y j ≠ 0 ↔ x j ≠ 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji
        have hyj : y j = x j + t * s := by simp [y, e]
        have hts_lt : |t * s| < |x j| := by
          rw [abs_mul, abs_of_pos ht_pos, habs_s, mul_one]
          exact (min_le_left _ _).trans_lt (half_lt_self hxi_pos)
        refine ⟨fun _ ↦ hxi, fun _ h0 ↦ ?_⟩
        rw [hyj] at h0
        have habs_eq : |t * s| = |x j| := by rw [eq_neg_of_add_eq_zero_right h0, abs_neg]
        linarith
      · have hyj : y j = x j := by simp [y, e, hji]
        rw [hyj]
    have hl0 : EuclideanSpace.l0Norm y = EuclideanSpace.l0Norm x :=
      l0Norm_eq_of_support_iff hsupp
    have hineq := hball y hy_lt
    rw [l0PenaltyEReal_toReal, l0PenaltyEReal_apply, hl0, EReal.coe_le_coe_iff] at hineq
    have hsub : y - x = (t * s) • e := add_sub_cancel_left x _
    rw [hsub, hyx_norm, ξ.map_smul, smul_eq_mul] at hineq
    have hmul : t * (s * ξ e) ≤ t * ε := by linarith
    rw [mul_le_mul_iff_right₀ ht_pos] at hmul
    linarith
  linarith [hle 1 (Or.inl rfl), hle (-1) (Or.inr rfl)]

/-- **Fréchet subdifferential of $\varphi(x) = \rho \|x\|_0$**: for `0 < ρ`, a continuous linear
functional `ξ` lies in `frechetSubdiff (l0PenaltyEReal ρ) x` if and only if `ξ` vanishes on every
coordinate basis vector `EuclideanSpace.single i 1` with `x i ≠ 0`. -/
theorem mem_frechetSubdiff_l0PenaltyEReal_iff {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :
    ξ ∈ VariationalAnalysis.frechetSubdiff (l0PenaltyEReal ρ) x ↔
      ∀ i : Fin n, x i ≠ 0 → ξ (EuclideanSpace.single i 1) = 0 := by
  constructor
  · intro hξ i hxi
    exact apply_single_eq_zero_of_mem_frechetSubdiff_l0PenaltyEReal hξ hxi
  · intro hzero
    refine ⟨l0PenaltyEReal_ne_bot ρ x, l0PenaltyEReal_ne_top ρ x, fun ε hε ↦ ?_⟩
    have hball : ∀ᶠ y : EuclideanSpace ℝ (Fin n) in 𝓝 x, ‖y - x‖ < ρ / (‖ξ‖ + 1) :=
      Metric.ball_mem_nhds x (div_pos hρ (by positivity))
    filter_upwards [eventually_support_subset_nhds x, hball] with y hsupp hdist
    rw [l0PenaltyEReal_toReal, l0PenaltyEReal_apply, EReal.coe_le_coe_iff]
    by_cases hall : ∀ i : Fin n, x i = 0 → y i = 0
    · have hξyx : ξ (y - x) = 0 := by
        rw [eucl_sum_single_decomp (y - x), map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [PiLp.sub_apply, ξ.map_smul, smul_eq_mul]
        by_cases hxi : x i = 0
        · rw [hxi, hall i hxi, sub_self, zero_mul]
        · rw [hzero i hxi, mul_zero]
      have hl0 : ρ * (EuclideanSpace.l0Norm x : ℝ) ≤ ρ * (EuclideanSpace.l0Norm y : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.2 (l0Norm_le_of_support_subset hsupp)) hρ.le
      linarith [mul_nonneg hε.le (norm_nonneg (y - x))]
    · push Not at hall
      rcases hall with ⟨i₀, hx0, hy0⟩
      have hl0_lt : EuclideanSpace.l0Norm x + 1 ≤ EuclideanSpace.l0Norm y :=
        l0Norm_lt_of_support_ssubset hsupp hx0 hy0
      have hl0_real : (EuclideanSpace.l0Norm x : ℝ) + 1 ≤ (EuclideanSpace.l0Norm y : ℝ) := by
        exact_mod_cast hl0_lt
      have hρ_le : ρ * (EuclideanSpace.l0Norm x : ℝ) + ρ ≤ ρ * (EuclideanSpace.l0Norm y : ℝ) := by
        nlinarith
      have hξ_bound : ξ (y - x) ≤ ρ := by
        have h1 : ξ (y - x) ≤ (‖ξ‖ + 1) * ‖y - x‖ := by
          have hnorm := (Real.le_norm_self (ξ (y - x))).trans (ξ.le_opNorm (y - x))
          linarith [mul_le_mul_of_nonneg_right (show ‖ξ‖ ≤ ‖ξ‖ + 1 by linarith)
            (norm_nonneg (y - x))]
        have h2 : (‖ξ‖ + 1) * ‖y - x‖ ≤ ρ := by
          have hM : 0 < ‖ξ‖ + 1 := by positivity
          have hmul := mul_le_mul_of_nonneg_left hdist.le hM.le
          rwa [mul_div_cancel₀ ρ hM.ne'] at hmul
        exact h1.trans h2
      linarith [mul_nonneg hε.le (norm_nonneg (y - x))]

/-- **Limiting subdifferential of $\varphi(x) = \rho \|x\|_0$**: for `0 < ρ`, a continuous linear
functional `ξ` lies in `limitingSubdiff (l0PenaltyEReal ρ) x` if and only if `ξ` vanishes on
every coordinate basis vector `EuclideanSpace.single i 1` with `x i ≠ 0`. -/
theorem mem_limitingSubdiff_l0PenaltyEReal_iff {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :
    ξ ∈ VariationalAnalysis.limitingSubdiff (l0PenaltyEReal ρ) x ↔
      ∀ i : Fin n, x i ≠ 0 → ξ (EuclideanSpace.single i 1) = 0 := by
  constructor
  · rintro ⟨_, _, u, η, hmem, hu, _, hη⟩ i hxi
    let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    have hu_i : Tendsto (fun k ↦ u k i) atTop (𝓝 (x i)) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).continuousAt.tendsto).comp hu
    have hev : ∀ᶠ k in atTop, η k e = 0 := by
      filter_upwards [hu_i.eventually_ne hxi] with k hk
      exact (mem_frechetSubdiff_l0PenaltyEReal_iff hρ (u k) (η k)).1 (hmem k) i hk
    have hηe : Tendsto (fun k ↦ η k e) atTop (𝓝 (ξ e)) :=
      ((ContinuousLinearMap.apply ℝ ℝ e).continuous.tendsto ξ).comp hη
    exact tendsto_nhds_unique hηe (tendsto_const_nhds.congr' (hev.mono fun _ hk ↦ hk.symm))
  · intro hzero
    exact VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff (l0PenaltyEReal ρ) x
      ((mem_frechetSubdiff_l0PenaltyEReal_iff hρ x ξ).2 hzero)

/-- For `0 < ρ`, the Fréchet and limiting subdifferentials of `l0PenaltyEReal ρ` coincide at every
point `x : EuclideanSpace ℝ (Fin n)`. -/
theorem frechetSubdiff_l0PenaltyEReal_eq_limitingSubdiff {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.frechetSubdiff (l0PenaltyEReal ρ) x =
      VariationalAnalysis.limitingSubdiff (l0PenaltyEReal ρ) x := by
  ext ξ
  rw [mem_frechetSubdiff_l0PenaltyEReal_iff hρ, mem_limitingSubdiff_l0PenaltyEReal_iff hρ]

/-- Euclidean gradient/vector version of the Fréchet subdifferential of `l0PenaltyEReal ρ`:
for `0 < ρ`, `toDual s ∈ frechetSubdiff (l0PenaltyEReal ρ) x` if and only if `s i = 0` whenever
`x i ≠ 0`. -/
theorem mem_frechetSubdiff_l0PenaltyEReal_toDual_iff {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (x s : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) s ∈
        VariationalAnalysis.frechetSubdiff (l0PenaltyEReal ρ) x ↔
      ∀ i : Fin n, x i ≠ 0 → s i = 0 := by
  rw [mem_frechetSubdiff_l0PenaltyEReal_iff hρ]
  refine forall₂_congr fun i _ ↦ ?_
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]

/-- Euclidean gradient/vector version of the limiting subdifferential of `l0PenaltyEReal ρ`:
for `0 < ρ`, `toDual s ∈ limitingSubdiff (l0PenaltyEReal ρ) x` if and only if `s i = 0` whenever
`x i ≠ 0`. -/
theorem mem_limitingSubdiff_l0PenaltyEReal_toDual_iff {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (x s : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) s ∈
        VariationalAnalysis.limitingSubdiff (l0PenaltyEReal ρ) x ↔
      ∀ i : Fin n, x i ≠ 0 → s i = 0 := by
  rw [← frechetSubdiff_l0PenaltyEReal_eq_limitingSubdiff hρ x]
  exact mem_frechetSubdiff_l0PenaltyEReal_toDual_iff hρ x s

private lemma toDual_symm_apply_eq {n : ℕ} (ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)))
    (i : Fin n) :
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ξ) i =
      ξ (EuclideanSpace.single i 1) := by
  set s : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ξ
  have hs : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) s = ξ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply ξ
  rw [← hs, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]
  simp

/-- Composite S-stationarity characterization for minimizing `(f y : EReal) + l0PenaltyEReal ρ y`
over `X ⊆ EuclideanSpace ℝ (Fin n)` when `0 < ρ` and `f` is differentiable at `x`. -/
theorem isSStationary_add_l0PenaltyEReal_iff_of_differentiableAt {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    IsSStationary (fun y ↦ (f y : EReal) + l0PenaltyEReal ρ y) X x ↔
      x ∈ X ∧ ∃ s : EuclideanSpace ℝ (Fin n),
        (∀ i : Fin n, x i ≠ 0 → s i = 0) ∧
        -(fderiv ℝ f x + InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) s) ∈
          VariationalAnalysis.frechetNormalCone X x := by
  rw [isSStationary_add_iff_of_differentiableAt hf]
  refine and_congr_right' ⟨fun ⟨ξ, hξ, hN⟩ ↦ ?_, fun ⟨s, hs, hN⟩ ↦ ?_⟩
  · refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ξ, fun i hxi ↦ ?_, ?_⟩
    · rw [toDual_symm_apply_eq]
      exact (mem_frechetSubdiff_l0PenaltyEReal_iff hρ x ξ).1 hξ i hxi
    · rwa [(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply ξ]
  · exact ⟨InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) s,
      (mem_frechetSubdiff_l0PenaltyEReal_toDual_iff hρ x s).2 hs, hN⟩

/-- Composite M-stationarity characterization for minimizing `(f y : EReal) + l0PenaltyEReal ρ y`
over `X ⊆ EuclideanSpace ℝ (Fin n)` when `0 < ρ` and `f` is `C¹` at `x`. -/
theorem isMStationary_add_l0PenaltyEReal_iff_of_contDiffAt {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 1 f x) :
    IsMStationary (fun y ↦ (f y : EReal) + l0PenaltyEReal ρ y) X x ↔
      x ∈ X ∧ ∃ s : EuclideanSpace ℝ (Fin n),
        (∀ i : Fin n, x i ≠ 0 → s i = 0) ∧
        -(fderiv ℝ f x + InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) s) ∈
          VariationalAnalysis.limitingNormalCone X x := by
  rw [isMStationary_add_iff_of_contDiffAt hf]
  refine and_congr_right' ⟨fun ⟨ξ, hξ, hN⟩ ↦ ?_, fun ⟨s, hs, hN⟩ ↦ ?_⟩
  · refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ξ, fun i hxi ↦ ?_, ?_⟩
    · rw [toDual_symm_apply_eq]
      exact (mem_limitingSubdiff_l0PenaltyEReal_iff hρ x ξ).1 hξ i hxi
    · rwa [(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply ξ]
  · exact ⟨InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) s,
      (mem_limitingSubdiff_l0PenaltyEReal_toDual_iff hρ x s).2 hs, hN⟩

end L0Subdiff

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Concrete `Fin 2` witness on `x = (1, 0) = EuclideanSpace.single 0 1` confirming:
1. positive and negative subdifferential membership for `l0PenaltyEReal 1` (`e₁` belongs to both
   Fréchet and limiting subdifferentials, whereas `e₀` belongs to neither);
2. sharpness of `0 < ρ`: at `ρ = 0`, `e₁ ∉ frechetSubdiff (l0PenaltyEReal 0) x` (nor in
   `limitingSubdiff`). -/
theorem exists_fin_two_l0PenaltyEReal_subdiff_witness :
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    x 0 = 1 ∧ x 1 = 0 ∧
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₁ ∈
        VariationalAnalysis.frechetSubdiff (l0PenaltyEReal 1) x ∧
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₁ ∈
        VariationalAnalysis.limitingSubdiff (l0PenaltyEReal 1) x ∧
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₀ ∉
        VariationalAnalysis.frechetSubdiff (l0PenaltyEReal 1) x ∧
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₀ ∉
        VariationalAnalysis.limitingSubdiff (l0PenaltyEReal 1) x ∧
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₁ ∉
        VariationalAnalysis.frechetSubdiff (l0PenaltyEReal 0) x ∧
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₁ ∉
        VariationalAnalysis.limitingSubdiff (l0PenaltyEReal 0) x := by
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hx0 : x 0 = 1 := by simp [x]
  have hx1 : x 1 = 0 := by simp [x]
  have he1_zero : ∀ i : Fin 2, x i ≠ 0 → e₁ i = 0 := fun i hi ↦ by
    fin_cases i
    · simp [e₁]
    · exfalso; exact hi hx1
  have he1_frechet :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₁ ∈
        VariationalAnalysis.frechetSubdiff (l0PenaltyEReal 1) x :=
    (mem_frechetSubdiff_l0PenaltyEReal_toDual_iff one_pos x e₁).2 he1_zero
  have he1_lim :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₁ ∈
        VariationalAnalysis.limitingSubdiff (l0PenaltyEReal 1) x :=
    (mem_limitingSubdiff_l0PenaltyEReal_toDual_iff one_pos x e₁).2 he1_zero
  have he0_not_frechet :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₀ ∉
        VariationalAnalysis.frechetSubdiff (l0PenaltyEReal 1) x := by
    rw [mem_frechetSubdiff_l0PenaltyEReal_toDual_iff one_pos x e₀]
    intro h
    have h0 := h 0 (by simp [hx0])
    simp [e₀] at h0
  have he0_not_lim :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₀ ∉
        VariationalAnalysis.limitingSubdiff (l0PenaltyEReal 1) x := by
    rw [← frechetSubdiff_l0PenaltyEReal_eq_limitingSubdiff one_pos x]
    exact he0_not_frechet
  have he1_not_frechet_zero :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₁ ∉
        VariationalAnalysis.frechetSubdiff (l0PenaltyEReal 0) x := by
    intro h
    obtain ⟨δ, hδ, hball⟩ :=
      (VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos.1 h).2.2 (1 / 2) (by norm_num)
    let t : ℝ := δ / 2
    have ht_pos : 0 < t := half_pos hδ
    have he1_norm : ‖e₁‖ = 1 := by simp [e₁]
    have hnorm : ‖t • e₁‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he1_norm, mul_one]
    have hineq := hball (x + t • e₁)
      (by rw [add_sub_cancel_left, hnorm]; exact half_lt_self hδ)
    have hsub : (x + t • e₁) - x = t • e₁ := add_sub_cancel_left x _
    rw [l0PenaltyEReal_toReal, l0PenaltyEReal_apply, zero_mul, zero_mul, hsub, hnorm,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he1_norm, one_pow, mul_one, zero_add,
      EReal.coe_le_coe_iff] at hineq
    linarith
  have he1_not_lim_zero :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₁ ∉
        VariationalAnalysis.limitingSubdiff (l0PenaltyEReal 0) x := by
    intro h
    rcases h with ⟨_, _, u, η, hmem, _, _, hη⟩
    have hconst0 : ∀ k, η k = 0 := fun k ↦ by
      have hk := hmem k
      have hsub : l0PenaltyEReal (n := 2) 0 =
          VariationalAnalysis.charIndicator (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := by
        ext z; simp [l0PenaltyEReal_apply]
      rw [hsub, VariationalAnalysis.mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone,
        VariationalAnalysis.frechetNormalCone_eq_singleton_zero_of_mem_nhds Filter.univ_mem,
        Set.mem_singleton_iff] at hk
      exact hk
    have hξ0 : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₁ = 0 :=
      tendsto_nhds_unique hη
        (tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ (hconst0 k).symm))
    have hval := congrArg (fun ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦ ξ e₁) hξ0
    simp [InnerProductSpace.toDual_apply_apply, e₁] at hval
  exact ⟨hx0, hx1, he1_frechet, he1_lim, he0_not_frechet, he0_not_lim,
    he1_not_frechet_zero, he1_not_lim_zero⟩

/-- Concrete `Fin 2` stationarity witness on `VariationalAnalysis.coordAxesSet`:
with `f x = -x 0`, the origin `0` is S-stationary (hence M-stationary) for the penalized problem
`(f · : EReal) + l0PenaltyEReal 1 ·`, while for the unpenalized smooth problem `(f · : EReal)` it
is M-stationary yet not S-stationary. -/
theorem exists_fin_two_stationarity_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(x 0)
    IsSStationary (fun y ↦ (f y : EReal) + l0PenaltyEReal 1 y)
        VariationalAnalysis.coordAxesSet 0 ∧
      IsMStationary (fun y ↦ (f y : EReal) + l0PenaltyEReal 1 y)
        VariationalAnalysis.coordAxesSet 0 ∧
      IsMStationary (fun y ↦ (f y : EReal)) VariationalAnalysis.coordAxesSet 0 ∧
      ¬ IsSStationary (fun y ↦ (f y : EReal)) VariationalAnalysis.coordAxesSet 0 := by
  let p₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(x 0)
  have hf_eq : f = ⇑(-p₀) := rfl
  have hf_diff : DifferentiableAt ℝ f 0 := by rw [hf_eq]; exact (-p₀).differentiableAt
  have hf_c1 : ContDiffAt ℝ 1 f 0 := by rw [hf_eq]; exact (-p₀).contDiff.contDiffAt
  have hf_fderiv : fderiv ℝ f 0 = -p₀ := by rw [hf_eq]; exact (-p₀).fderiv
  have hS_pen :
      IsSStationary (fun y ↦ (f y : EReal) + l0PenaltyEReal 1 y)
        VariationalAnalysis.coordAxesSet 0 := by
    rw [isSStationary_add_iff_of_differentiableAt hf_diff, hf_fderiv]
    refine ⟨VariationalAnalysis.zero_mem_coordAxesSet, p₀, ?_, ?_⟩
    · exact (mem_frechetSubdiff_l0PenaltyEReal_iff one_pos 0 p₀).2 fun i hi ↦
        False.elim (hi rfl)
    · rw [neg_add_cancel, neg_zero]
      exact VariationalAnalysis.zero_mem_frechetNormalCone_iff.2
        VariationalAnalysis.zero_mem_coordAxesSet
  have hM_pen :
      IsMStationary (fun y ↦ (f y : EReal) + l0PenaltyEReal 1 y)
        VariationalAnalysis.coordAxesSet 0 :=
    hS_pen.isMStationary
  have hf_fun : (fun y ↦ (f y : EReal)) =
      fun y ↦ (f y : EReal) + VariationalAnalysis.charIndicator Set.univ y := by
    ext y; simp
  have hM_unpen : IsMStationary (fun y ↦ (f y : EReal)) VariationalAnalysis.coordAxesSet 0 := by
    rw [hf_fun, isMStationary_add_iff_of_contDiffAt hf_c1, hf_fderiv]
    refine ⟨VariationalAnalysis.zero_mem_coordAxesSet, 0, ?_, ?_⟩
    · rw [VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone
        (Set.mem_univ _),
        VariationalAnalysis.limitingNormalCone_eq_singleton_zero_of_isOpen isOpen_univ
          (Set.mem_univ _), Set.mem_singleton_iff]
    · rw [add_zero, neg_neg, VariationalAnalysis.mem_limitingNormalCone_coordAxesSet_zero_iff]
      exact Or.inr (by simp [p₀])
  have hnotS_unpen :
      ¬ IsSStationary (fun y ↦ (f y : EReal)) VariationalAnalysis.coordAxesSet 0 := by
    rw [hf_fun, isSStationary_add_iff_of_differentiableAt hf_diff, hf_fderiv]
    rintro ⟨_, ξ, hξ, hN⟩
    rw [VariationalAnalysis.mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone,
      VariationalAnalysis.frechetNormalCone_eq_singleton_zero_of_mem_nhds Filter.univ_mem,
      Set.mem_singleton_iff] at hξ
    rw [hξ, add_zero, neg_neg, VariationalAnalysis.frechetNormalCone_coordAxesSet_zero,
      Set.mem_singleton_iff] at hN
    have h1 := congrArg (fun ω : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦
      ω (EuclideanSpace.single 0 1)) hN
    simp [p₀] at h1
  exact ⟨hS_pen, hM_pen, hM_unpen, hnotS_unpen⟩

end Witnesses

end Papers.arxiv_2312_15706
