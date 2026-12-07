module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Xiaoming Yuan, Hangrui Yue,
"Accelerated primal-dual methods with enlarged step sizes and operator learning for nonsmooth
optimal control problems", arXiv:2307.00296 (v2), https://arxiv.org/abs/2307.00296v2.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2307_00296.ProblemSetup

/-!
# ADMM Saddle-Point Formulation, KKT System, and Variational Inequalities

Augmented-multiplier Lagrangian saddle-point formulation, first-order subdifferential KKT
optimality conditions, real and extended-real variational inequality characterizations, four-way
equivalence, and unique existence of the saddle triple $(u^\star, y^\star, \lambda^\star)$ under
standard Lean axioms:

- **ADMM Lagrangian and saddle points**: `admmControlLagrangian`, `IsControlSaddlePoint`, and
  equivalence with primal-dual saddle points (`isControlSaddlePoint_iff_isPdSaddlePoint`).
- **KKT and variational inequalities**: `IsControlKKTPoint`, `IsControlVIPoint`,
  `IsControlVIERealPoint`, four-way `List.TFAE` equivalence (`isControlSaddlePoint_tfae`), and
  existence/uniqueness (`existsUnique_isControlKKTPoint`, `existsUnique_isControlSaddlePoint`,
  `existsUnique_isControlVIPoint`).

## Main declarations

- `Papers.arxiv_2307_00296.admmControlLagrangian`,
  `Papers.arxiv_2307_00296.IsControlSaddlePoint`,
  `Papers.arxiv_2307_00296.IsControlKKTPoint`,
  `Papers.arxiv_2307_00296.IsControlVIPoint`,
  `Papers.arxiv_2307_00296.IsControlVIERealPoint`.
- `Papers.arxiv_2307_00296.isControlSaddlePoint_iff_isPdSaddlePoint`,
  `Papers.arxiv_2307_00296.isControlSaddlePoint_iff_isControlKKTPoint`,
  `Papers.arxiv_2307_00296.isControlSaddlePoint_iff_isControlVIPoint`,
  `Papers.arxiv_2307_00296.isControlSaddlePoint_tfae`.
- `Papers.arxiv_2307_00296.existsUnique_isControlKKTPoint`,
  `Papers.arxiv_2307_00296.existsUnique_isControlSaddlePoint`,
  `Papers.arxiv_2307_00296.existsUnique_isControlVIPoint`.

## Source correspondence

Anchored to `PDOL_final_1.tex` (`arXiv:2307.00296v2`, lines
275–299): `\label{saddle_admm}`, `\label{VIopt}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_00296

open scoped InnerProductSpace

private lemma coe_add_sub_comm {U : Type*} {θ : U → EReal} {u uStar : U} {L : ℝ}
    (hbot : θ uStar ≠ ⊥) (htop : θ uStar ≠ ⊤) :
    (θ uStar + ((-L : ℝ) : EReal) ≤ θ u) ↔ (0 ≤ θ u - θ uStar + (L : EReal)) := by
  rw [(EReal.coe_toReal htop hbot).symm]
  induction θ u with
  | bot => simp [EReal.bot_sub]
  | top => simp
  | coe s => simp only [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
             exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### ADMM Lagrangian, KKT Optimality, and Variational Inequalities -/

section ADMMOptimality

section ADMMLagrangianDefs
variable {U Y : Type*} [NormedAddCommGroup U] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedSpace ℝ U] (S : U →L[ℝ] Y) (y_d : Y)

/-- ADMM Lagrangian functional $g(u) + f(y) + \langle \lambda, Su - y \rangle_Y$. -/
noncomputable def admmControlLagrangian (α : ℝ) (θ : U → EReal) (u : U) (y lam : Y) : EReal :=
  controlRegFunctional α θ u + ((trackingCost y_d y + ⟪lam, S u - y⟫_ℝ : ℝ) : EReal)
theorem admmControlLagrangian_def (α : ℝ) (θ : U → EReal) (u : U) (y lam : Y) :
    admmControlLagrangian S y_d α θ u y lam =
      controlRegFunctional α θ u + ((trackingCost y_d y + ⟪lam, S u - y⟫_ℝ : ℝ) : EReal) := by rfl
@[grind =] theorem admmControlLagrangian_apply (α : ℝ) (θ : U → EReal) (u : U) (y lam : Y) :
    admmControlLagrangian S y_d α θ u y lam = ((((α / 2) * ‖u‖ ^ 2 : ℝ) : EReal) + θ u) +
      (((1 / 2 : ℝ) * ‖y - y_d‖ ^ 2 + ⟪lam, S u - y⟫_ℝ : ℝ) : EReal) := by
  rw [admmControlLagrangian_def, controlRegFunctional_def, trackingCost_def]
@[simp, grind =] theorem admmControlLagrangian_zero_lam (α : ℝ) (θ : U → EReal) (u : U) (y : Y) :
    admmControlLagrangian S y_d α θ u y 0 = optimalControlConstrainedObj y_d α θ u y := by
  rw [admmControlLagrangian_def, optimalControlConstrainedObj_def, trackingCostEReal_def,
    inner_zero_left, add_zero, add_comm]
theorem admmControlLagrangian_of_feasible (α : ℝ) (θ : U → EReal) {u : U} {y : Y}
    (hfeas : y = S u) (lam : Y) :
    admmControlLagrangian S y_d α θ u y lam = optimalControlReducedObj S y_d α θ u := by
  subst hfeas; rw [admmControlLagrangian_def, optimalControlReducedObj_def, trackingCostEReal_def,
    sub_self, inner_zero_right, add_zero, add_comm]

/-- Saddle point predicate for the ADMM optimal control Lagrangian. -/
def IsControlSaddlePoint (α : ℝ) (θ : U → EReal) (uStar : U) (yStar lamStar : Y) : Prop :=
  (∀ lam : Y, admmControlLagrangian S y_d α θ uStar yStar lam ≤
      admmControlLagrangian S y_d α θ uStar yStar lamStar) ∧
    (∀ u : U, ∀ y : Y, admmControlLagrangian S y_d α θ uStar yStar lamStar ≤
      admmControlLagrangian S y_d α θ u y lamStar)
theorem isControlSaddlePoint_def (α : ℝ) (θ : U → EReal) (uStar : U) (yStar lamStar : Y) :
    IsControlSaddlePoint S y_d α θ uStar yStar lamStar =
      ((∀ lam : Y, admmControlLagrangian S y_d α θ uStar yStar lam ≤
          admmControlLagrangian S y_d α θ uStar yStar lamStar) ∧
        (∀ u : U, ∀ y : Y, admmControlLagrangian S y_d α θ uStar yStar lamStar ≤
          admmControlLagrangian S y_d α θ u y lamStar)) := by rfl
@[simp, grind =] theorem isControlSaddlePoint_iff {S : U →L[ℝ] Y} {y_d : Y} {α : ℝ}
    {θ : U → EReal} {uStar : U} {yStar lamStar : Y} :
    IsControlSaddlePoint S y_d α θ uStar yStar lamStar ↔
      (∀ lam : Y, admmControlLagrangian S y_d α θ uStar yStar lam ≤
          admmControlLagrangian S y_d α θ uStar yStar lamStar) ∧
        (∀ u : U, ∀ y : Y, admmControlLagrangian S y_d α θ uStar yStar lamStar ≤
          admmControlLagrangian S y_d α θ u y lamStar) := by rfl

end ADMMLagrangianDefs

section HilbertKKT

variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] (S : U →L[ℝ] Y) (y_d : Y)

/-- First-order KKT optimality conditions for the ADMM optimal control saddle problem. -/
def IsControlKKTPoint (α : ℝ) (θ : U → EReal) (uStar : U) (yStar lamStar : Y) : Prop :=
  -(α • uStar + ContinuousLinearMap.adjoint S lamStar) ∈
      TauCeti.subdifferential (innerₗ U) θ uStar ∧
    yStar - y_d - lamStar = 0 ∧ -S uStar + yStar = 0
theorem isControlKKTPoint_def (α : ℝ) (θ : U → EReal) (uStar : U) (yStar lamStar : Y) :
    IsControlKKTPoint S y_d α θ uStar yStar lamStar =
      (-(α • uStar + ContinuousLinearMap.adjoint S lamStar) ∈
          TauCeti.subdifferential (innerₗ U) θ uStar ∧
        yStar - y_d - lamStar = 0 ∧ -S uStar + yStar = 0) := by rfl
@[simp, grind =] theorem isControlKKTPoint_iff {S : U →L[ℝ] Y} {y_d : Y} {α : ℝ} {θ : U → EReal}
    {uStar : U} {yStar lamStar : Y} : IsControlKKTPoint S y_d α θ uStar yStar lamStar ↔
      -(α • uStar + ContinuousLinearMap.adjoint S lamStar) ∈
          TauCeti.subdifferential (innerₗ U) θ uStar ∧
        yStar - y_d - lamStar = 0 ∧ -S uStar + yStar = 0 := by rfl

/-- Real-valued variational inequality optimality system for the optimal control problem. -/
def IsControlVIPoint (α : ℝ) (θ : U → EReal) (uStar : U) (yStar lamStar : Y) : Prop :=
  θ uStar ≠ ⊥ ∧ θ uStar ≠ ⊤ ∧
    (∀ u : U, θ u ≠ ⊤ → (θ u).toReal - (θ uStar).toReal +
      ⟪u - uStar, α • uStar + ContinuousLinearMap.adjoint S lamStar⟫_ℝ ≥ 0) ∧
    (∀ y : Y, ⟪y - yStar, yStar - y_d - lamStar⟫_ℝ ≥ 0) ∧
    (∀ q : Y, ⟪q - lamStar, -S uStar + yStar⟫_ℝ ≥ 0)
theorem isControlVIPoint_def (α : ℝ) (θ : U → EReal) (uStar : U) (yStar lamStar : Y) :
    IsControlVIPoint S y_d α θ uStar yStar lamStar =
      (θ uStar ≠ ⊥ ∧ θ uStar ≠ ⊤ ∧
        (∀ u : U, θ u ≠ ⊤ → (θ u).toReal - (θ uStar).toReal +
          ⟪u - uStar, α • uStar + ContinuousLinearMap.adjoint S lamStar⟫_ℝ ≥ 0) ∧
        (∀ y : Y, ⟪y - yStar, yStar - y_d - lamStar⟫_ℝ ≥ 0) ∧
        (∀ q : Y, ⟪q - lamStar, -S uStar + yStar⟫_ℝ ≥ 0)) := by rfl
@[simp, grind =] theorem isControlVIPoint_iff {S : U →L[ℝ] Y} {y_d : Y} {α : ℝ}
    {θ : U → EReal} {uStar : U} {yStar lamStar : Y} :
    IsControlVIPoint S y_d α θ uStar yStar lamStar ↔ θ uStar ≠ ⊥ ∧ θ uStar ≠ ⊤ ∧
      (∀ u : U, θ u ≠ ⊤ → (θ u).toReal - (θ uStar).toReal +
        ⟪u - uStar, α • uStar + ContinuousLinearMap.adjoint S lamStar⟫_ℝ ≥ 0) ∧
      (∀ y : Y, ⟪y - yStar, yStar - y_d - lamStar⟫_ℝ ≥ 0) ∧
      (∀ q : Y, ⟪q - lamStar, -S uStar + yStar⟫_ℝ ≥ 0) := by rfl

/-- Extended-real variational inequality optimality system for the optimal control problem. -/
def IsControlVIERealPoint (α : ℝ) (θ : U → EReal) (uStar : U) (yStar lamStar : Y) : Prop :=
  θ uStar ≠ ⊥ ∧ θ uStar ≠ ⊤ ∧
    (∀ u : U, θ u - θ uStar +
      ((⟪u - uStar, α • uStar + ContinuousLinearMap.adjoint S lamStar⟫_ℝ : ℝ) : EReal) ≥ 0) ∧
    (∀ y : Y, ⟪y - yStar, yStar - y_d - lamStar⟫_ℝ ≥ 0) ∧
    (∀ q : Y, ⟪q - lamStar, -S uStar + yStar⟫_ℝ ≥ 0)
theorem isControlVIERealPoint_def (α : ℝ) (θ : U → EReal) (uStar : U) (yStar lamStar : Y) :
    IsControlVIERealPoint S y_d α θ uStar yStar lamStar =
      (θ uStar ≠ ⊥ ∧ θ uStar ≠ ⊤ ∧
        (∀ u : U, θ u - θ uStar +
          ((⟪u - uStar, α • uStar + ContinuousLinearMap.adjoint S lamStar⟫_ℝ : ℝ) : EReal) ≥ 0) ∧
        (∀ y : Y, ⟪y - yStar, yStar - y_d - lamStar⟫_ℝ ≥ 0) ∧
        (∀ q : Y, ⟪q - lamStar, -S uStar + yStar⟫_ℝ ≥ 0)) := by rfl
@[simp, grind =] theorem isControlVIERealPoint_iff {S : U →L[ℝ] Y} {y_d : Y} {α : ℝ}
    {θ : U → EReal} {uStar : U} {yStar lamStar : Y} :
    IsControlVIERealPoint S y_d α θ uStar yStar lamStar ↔ θ uStar ≠ ⊥ ∧ θ uStar ≠ ⊤ ∧
      (∀ u : U, θ u - θ uStar +
        ((⟪u - uStar, α • uStar + ContinuousLinearMap.adjoint S lamStar⟫_ℝ : ℝ) : EReal) ≥ 0) ∧
      (∀ y : Y, ⟪y - yStar, yStar - y_d - lamStar⟫_ℝ ≥ 0) ∧
      (∀ q : Y, ⟪q - lamStar, -S uStar + yStar⟫_ℝ ≥ 0) := by rfl

/-- Equivalence between real-valued and extended-real VIs when $\theta \neq -\infty$. -/
theorem isControlVIPoint_iff_isControlVIERealPoint {S : U →L[ℝ] Y} {y_d : Y} {α : ℝ}
    {θ : U → EReal} (hθ_bot : ∀ u, θ u ≠ ⊥) {uStar : U} {yStar lamStar : Y} :
    IsControlVIPoint S y_d α θ uStar yStar lamStar ↔
      IsControlVIERealPoint S y_d α θ uStar yStar lamStar := by
  rw [isControlVIPoint_iff, isControlVIERealPoint_iff]
  refine and_congr_right fun hbot ↦ and_congr_right fun htop ↦ and_congr_left fun _ ↦ ?_
  have huStar_eq : θ uStar = ((θ uStar).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
  refine ⟨fun h u ↦ ?_, fun h u hu ↦ ?_⟩
  · rcases eq_or_ne (θ u) ⊤ with hut | hut
    · rw [hut, huStar_eq, EReal.top_sub_coe, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    · have hreal := h u hut; change (0 : EReal) ≤ _
      rw [← EReal.coe_toReal hut (hθ_bot u), huStar_eq, ← EReal.coe_sub, ← EReal.coe_add,
        ← EReal.coe_zero, EReal.coe_le_coe_iff]; exact hreal
  · have hereal := h u; change (0 : EReal) ≤ _ at hereal
    rw [← EReal.coe_toReal hu (hθ_bot u), huStar_eq, ← EReal.coe_sub, ← EReal.coe_add,
      ← EReal.coe_zero, EReal.coe_le_coe_iff] at hereal; exact hereal

theorem isControlVIPoint_coe_iff {S : U →L[ℝ] Y} {y_d : Y} {α : ℝ} {θ₀ : U → ℝ}
    {uStar : U} {yStar lamStar : Y} :
    IsControlVIPoint S y_d α (fun u ↦ (θ₀ u : EReal)) uStar yStar lamStar ↔
      (∀ u : U, θ₀ u - θ₀ uStar +
          ⟪u - uStar, α • uStar + ContinuousLinearMap.adjoint S lamStar⟫_ℝ ≥ 0) ∧
        (∀ y : Y, ⟪y - yStar, yStar - y_d - lamStar⟫_ℝ ≥ 0) ∧
        (∀ q : Y, ⟪q - lamStar, -S uStar + yStar⟫_ℝ ≥ 0) := by
  simp [isControlVIPoint_iff]

/-- Unconditional equivalence between KKT optimality and extended-real VIs. -/
theorem isControlKKTPoint_iff_isControlVIERealPoint {S : U →L[ℝ] Y} {y_d : Y} {α : ℝ}
    {θ : U → EReal} {uStar : U} {yStar lamStar : Y} :
    IsControlKKTPoint S y_d α θ uStar yStar lamStar ↔
      IsControlVIERealPoint S y_d α θ uStar yStar lamStar := by
  have hvec : ∀ v : Y, v = 0 ↔ ∀ z : Y, ⟪z, v⟫_ℝ ≥ 0 := fun v ↦
    ⟨fun hv z ↦ by rw [hv, inner_zero_right], fun hz ↦ by
      have hle : ⟪-v, v⟫_ℝ ≥ 0 := hz (-v); rw [inner_neg_left, real_inner_self_eq_norm_sq] at hle
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _)))⟩
  have hvi_y : (yStar - y_d - lamStar = 0) ↔ ∀ y : Y, ⟪y - yStar, yStar - y_d - lamStar⟫_ℝ ≥ 0 :=
    ⟨fun h y ↦ by rw [h, inner_zero_right], fun h ↦
      (hvec _).2 fun z ↦ by simpa only [add_sub_cancel_left] using h (yStar + z)⟩
  have hvi_q : (-S uStar + yStar = 0) ↔ ∀ q : Y, ⟪q - lamStar, -S uStar + yStar⟫_ℝ ≥ 0 :=
    ⟨fun h q ↦ by rw [h, inner_zero_right], fun h ↦
      (hvec _).2 fun z ↦ by simpa only [add_sub_cancel_left] using h (lamStar + z)⟩
  rw [isControlKKTPoint_iff, isControlVIERealPoint_iff, TauCeti.mem_subdifferential_iff,
    hvi_y, hvi_q]
  refine ⟨fun ⟨⟨hbot, htop, hsub⟩, hy, hq⟩ ↦ ⟨hbot, htop, fun u ↦ ?_, hy, hq⟩,
    fun ⟨hbot, htop, hsub, hy, hq⟩ ↦ ⟨⟨hbot, htop, fun u ↦ ?_⟩, hy, hq⟩⟩
  · have hu := hsub u; rw [innerₗ_apply_apply, inner_neg_right] at hu
    exact (coe_add_sub_comm hbot htop).1 hu
  · rw [innerₗ_apply_apply, inner_neg_right]; exact (coe_add_sub_comm hbot htop).2 (hsub u)

/-- Equivalence between KKT optimality and real-valued VIs when $\theta \neq -\infty$. -/
theorem isControlKKTPoint_iff_isControlVIPoint {S : U →L[ℝ] Y} {y_d : Y} {α : ℝ}
    {θ : U → EReal} (hθ_bot : ∀ u, θ u ≠ ⊥) {uStar : U} {yStar lamStar : Y} :
    IsControlKKTPoint S y_d α θ uStar yStar lamStar ↔
      IsControlVIPoint S y_d α θ uStar yStar lamStar :=
  isControlKKTPoint_iff_isControlVIERealPoint.trans
    (isControlVIPoint_iff_isControlVIERealPoint hθ_bot).symm

end HilbertKKT

/-- Equivalence between ADMM saddle points and primal-dual saddle points under $y^\star = Su^\star$.
-/
theorem isControlSaddlePoint_iff_isPdSaddlePoint {U Y : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : U →L[ℝ] Y} {y_d : Y} {α : ℝ} {θ : U → EReal}
    (hθ_bot : ∀ u, θ u ≠ ⊥) (hθ_dom : ∃ u₀, θ u₀ ≠ ⊤) {uStar : U} {yStar lamStar : Y} :
    IsControlSaddlePoint S y_d α θ uStar yStar lamStar ↔
      yStar = S uStar ∧ IsPdSaddlePoint S y_d α θ uStar lamStar := by
  rw [isControlSaddlePoint_iff]
  constructor
  · intro ⟨hlam, huy⟩; obtain ⟨u₀, hu₀⟩ := hθ_dom
    have huStar_top : θ uStar ≠ ⊤ := fun htop ↦ by
      have hle := huy u₀ yStar
      rw [admmControlLagrangian_def, admmControlLagrangian_def, controlRegFunctional_def,
        controlRegFunctional_def, htop, EReal.coe_add_top,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hle
      exact EReal.add_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) hu₀) (EReal.coe_ne_top _) hle
    have hfeas : yStar = S uStar := by
      have htest := hlam (lamStar + (S uStar - yStar))
      rw [admmControlLagrangian_def, admmControlLagrangian_def,
        ← EReal.coe_toReal ((controlRegFunctional_ne_top_iff α).2 huStar_top)
          (controlRegFunctional_ne_bot (hθ_bot uStar)),
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, inner_add_left] at htest
      exact (sub_eq_zero.1 (real_inner_self_nonpos.1 (by linarith))).symm
    have hy_opt : yStar = y_d + lamStar := by
      have htest := huy uStar (y_d + lamStar)
      rw [admmControlLagrangian_def, admmControlLagrangian_def,
        ← EReal.coe_toReal ((controlRegFunctional_ne_top_iff α).2 huStar_top)
          (controlRegFunctional_ne_bot (hθ_bot uStar)),
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, trackingCost_def,
        trackingCost_def, hfeas, sub_self, inner_zero_right, add_zero, add_sub_cancel_left]
        at htest
      have hsq : 0 ≤ (1 / 2 : ℝ) * ‖yStar - (y_d + lamStar)‖ ^ 2 := by positivity
      rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right, real_inner_comm lamStar y_d] at hsq
      have hsub1 : ‖yStar - y_d‖ ^ 2 = ‖yStar‖ ^ 2 - 2 * ⟪yStar, y_d⟫_ℝ + ‖y_d‖ ^ 2 :=
        norm_sub_sq_real yStar y_d
      have hsub2 : ⟪lamStar, yStar - (y_d + lamStar)⟫_ℝ =
          ⟪lamStar, yStar⟫_ℝ - ⟪lamStar, y_d⟫_ℝ - ‖lamStar‖ ^ 2 := by
        rw [inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq]; ring
      have hc1 : ⟪yStar, y_d⟫_ℝ = ⟪y_d, yStar⟫_ℝ := real_inner_comm _ _
      have hc2 : ⟪yStar, lamStar⟫_ℝ = ⟪lamStar, yStar⟫_ℝ := real_inner_comm _ _
      have hc3 : ⟪y_d, lamStar⟫_ℝ = ⟪lamStar, y_d⟫_ℝ := real_inner_comm _ _
      rw [← hfeas] at htest
      have hnorm : ‖yStar - (y_d + lamStar)‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right, real_inner_comm lamStar y_d]
        linarith
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hnorm (sq_nonneg _))))
    refine ⟨hfeas, isPdSaddlePoint_iff.2 ⟨fun p ↦ ?_, fun u ↦ ?_⟩⟩
    · rw [pdSaddleFunctional_eq, pdSaddleFunctional_eq]
      refine add_le_add_right (EReal.coe_le_coe_iff.2 ?_) _
      rw [← hfeas, hy_opt, add_sub_cancel_left]
      have hsq : 0 ≤ (1 / 2 : ℝ) * ‖p - lamStar‖ ^ 2 := by positivity
      rw [norm_sub_sq_real] at hsq; linarith [real_inner_self_eq_norm_sq lamStar]
    · have hu_le := huy u yStar
      have hsu : S uStar - yStar = 0 := by rw [hfeas, sub_self]
      rw [admmControlLagrangian_def, admmControlLagrangian_def, hsu, inner_zero_right, add_zero]
        at hu_le
      have hconst0 : ⟪lamStar, S uStar - y_d⟫_ℝ - (1 / 2 : ℝ) * ‖lamStar‖ ^ 2 =
          trackingCost y_d yStar := by
        rw [← hfeas, trackingCost_def, show yStar - y_d = lamStar by rw [hy_opt]; abel,
          real_inner_self_eq_norm_sq]; ring
      have hconst : ∀ v : U, ⟪lamStar, S v - y_d⟫_ℝ - (1 / 2 : ℝ) * ‖lamStar‖ ^ 2 =
          trackingCost y_d yStar + ⟪lamStar, S v - yStar⟫_ℝ := fun v ↦ by
        rw [trackingCost_def]
        have hlam_eq : lamStar = yStar - y_d := by rw [hy_opt]; abel
        rw [show S v - y_d = (S v - yStar) + lamStar by rw [hlam_eq]; abel, inner_add_right,
          real_inner_self_eq_norm_sq, ← hlam_eq]; ring
      rw [pdSaddleFunctional_eq, pdSaddleFunctional_eq, hconst0, hconst u]; exact hu_le
  · rintro ⟨rfl, hsad⟩
    obtain ⟨_, hpStar⟩ := pdSaddlePoint_dual_eq hθ_bot hθ_dom hsad
    refine ⟨fun _ ↦ by simp only [admmControlLagrangian_def, sub_self, inner_zero_right, add_zero,
      le_refl], fun u y ↦ ?_⟩
    have hu_le := (isPdSaddlePoint_iff.1 hsad).2 u
    rw [pdSaddleFunctional_eq, pdSaddleFunctional_eq] at hu_le
    have hconst : (⟪lamStar, S uStar - y_d⟫_ℝ - (1 / 2 : ℝ) * ‖lamStar‖ ^ 2 : ℝ) =
        trackingCost y_d (S uStar) := by
      rw [hpStar, trackingCost_def, real_inner_self_eq_norm_sq]; ring
    have hbound : (⟪lamStar, S u - y_d⟫_ℝ - (1 / 2 : ℝ) * ‖lamStar‖ ^ 2 : ℝ) ≤
        trackingCost y_d y + ⟪lamStar, S u - y⟫_ℝ := by
      have hsq : 0 ≤ (1 / 2 : ℝ) * ‖y - S uStar‖ ^ 2 := by positivity
      rw [show S u - y_d = (S u - y) + (y - S uStar) + lamStar by rw [hpStar]; abel,
        inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, trackingCost_def,
        show y - y_d = (y - S uStar) + lamStar by rw [hpStar]; abel, norm_add_sq_real,
        real_inner_comm (y - S uStar) lamStar]
      linarith
    rw [admmControlLagrangian_def, admmControlLagrangian_def, sub_self, inner_zero_right,
      add_zero, ← hconst]
    exact hu_le.trans (add_le_add_right (EReal.coe_le_coe_iff.2 hbound) _)

section SaddleEquiv

variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] (S : U →L[ℝ] Y) (y_d : Y)

/-- Equivalence between ADMM saddle points and KKT points. -/
theorem isControlSaddlePoint_iff_isControlKKTPoint {S : U →L[ℝ] Y} {y_d : Y} {α : ℝ}
    (hα : 0 ≤ α) {θ : U → EReal} (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) {uStar : U} {yStar lamStar : Y} :
    IsControlSaddlePoint S y_d α θ uStar yStar lamStar ↔
      IsControlKKTPoint S y_d α θ uStar yStar lamStar := by
  rw [isControlSaddlePoint_iff_isPdSaddlePoint hθ_prop.ne_bot hθ_prop.exists_ne_top,
    isPdSaddlePoint_iff_subdifferential hα hθ_prop hθ_conv, isControlKKTPoint_iff]
  constructor
  · rintro ⟨hy, hlam, hsub⟩
    have hlam' : lamStar = yStar - y_d := by rw [hy, hlam]
    exact ⟨hsub, by rw [hlam']; abel, by rw [hy]; abel⟩
  · rintro ⟨hsub, hy, hq⟩
    refine ⟨eq_of_sub_eq_zero (by rw [← hq]; abel), eq_of_sub_eq_zero ?_, hsub⟩
    rw [show lamStar - (S uStar - y_d) = -(yStar - y_d - lamStar) + (-S uStar + yStar) by abel,
      hy, hq, neg_zero, add_zero]

/-- Equivalence between ADMM saddle points and variational inequalities. -/
theorem isControlSaddlePoint_iff_isControlVIPoint {S : U →L[ℝ] Y} {y_d : Y} {α : ℝ}
    (hα : 0 ≤ α) {θ : U → EReal} (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) {uStar : U} {yStar lamStar : Y} :
    IsControlSaddlePoint S y_d α θ uStar yStar lamStar ↔
      IsControlVIPoint S y_d α θ uStar yStar lamStar :=
  (isControlSaddlePoint_iff_isControlKKTPoint hα hθ_prop hθ_conv).trans
    (isControlKKTPoint_iff_isControlVIPoint hθ_prop.ne_bot)

/-- Four-way equivalence among ADMM saddle points, KKT points, real VIs, and EReal VIs. -/
theorem isControlSaddlePoint_tfae {α : ℝ} (hα : 0 ≤ α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (uStar : U) (yStar lamStar : Y) :
    List.TFAE [
      IsControlSaddlePoint S y_d α θ uStar yStar lamStar,
      IsControlKKTPoint S y_d α θ uStar yStar lamStar,
      IsControlVIPoint S y_d α θ uStar yStar lamStar,
      IsControlVIERealPoint S y_d α θ uStar yStar lamStar] := by
  refine List.tfae_of_forall (b := IsControlKKTPoint S y_d α θ uStar yStar lamStar) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact isControlSaddlePoint_iff_isControlKKTPoint hα hθ_prop hθ_conv
  · exact Iff.rfl
  · exact (isControlKKTPoint_iff_isControlVIPoint hθ_prop.ne_bot).symm
  · exact isControlKKTPoint_iff_isControlVIERealPoint.symm

/-- Existence and uniqueness of the KKT solution $(u^\star, y^\star, \lambda^\star)$. -/
theorem existsUnique_isControlKKTPoint {α : ℝ} (hα : 0 < α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ) :
    ∃! p : U × Y × Y, IsControlKKTPoint S y_d α θ p.1 p.2.1 p.2.2 := by
  obtain ⟨⟨uStar, pStar⟩, hp, huniq⟩ :=
    existsUnique_isPdSaddlePoint S y_d hα hθ_prop hθ_conv hθ_lsc
  obtain ⟨hp_eq, hsub⟩ := (isPdSaddlePoint_iff_subdifferential hα.le hθ_prop hθ_conv).1 hp
  refine ⟨(uStar, S uStar, pStar), isControlKKTPoint_iff.2 ⟨hsub, by rw [hp_eq]; abel, by abel⟩,
    fun ⟨u, y, lam⟩ hkkt ↦ ?_⟩
  have hpd : IsPdSaddlePoint S y_d α θ u lam :=
    ((isControlSaddlePoint_iff_isPdSaddlePoint hθ_prop.ne_bot hθ_prop.exists_ne_top).1
      ((isControlSaddlePoint_iff_isControlKKTPoint hα.le hθ_prop hθ_conv).2 hkkt)).2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (huniq (u, lam) hpd)
  have hfeas := (isControlKKTPoint_iff.1 hkkt).2.2
  exact Prod.ext rfl (Prod.ext (eq_of_sub_eq_zero (by rw [← hfeas]; abel)) rfl)

/-- Existence and uniqueness of the ADMM saddle point $(u^\star, y^\star, \lambda^\star)$. -/
theorem existsUnique_isControlSaddlePoint {α : ℝ} (hα : 0 < α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ) :
    ∃! p : U × Y × Y, IsControlSaddlePoint S y_d α θ p.1 p.2.1 p.2.2 := by
  obtain ⟨p, hp, huniq⟩ := existsUnique_isControlKKTPoint S y_d hα hθ_prop hθ_conv hθ_lsc
  exact ⟨p, (isControlSaddlePoint_iff_isControlKKTPoint hα.le hθ_prop hθ_conv).2 hp,
    fun q hq ↦ huniq q ((isControlSaddlePoint_iff_isControlKKTPoint hα.le hθ_prop hθ_conv).1 hq)⟩

/-- Existence and uniqueness of the variational inequality solution $(u^\star, y^\star,
\lambda^\star)$. -/
theorem existsUnique_isControlVIPoint {α : ℝ} (hα : 0 < α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ) :
    ∃! p : U × Y × Y, IsControlVIPoint S y_d α θ p.1 p.2.1 p.2.2 := by
  obtain ⟨p, hp, huniq⟩ := existsUnique_isControlKKTPoint S y_d hα hθ_prop hθ_conv hθ_lsc
  exact ⟨p, (isControlKKTPoint_iff_isControlVIPoint hθ_prop.ne_bot).1 hp,
    fun q hq ↦ huniq q ((isControlKKTPoint_iff_isControlVIPoint hθ_prop.ne_bot).2 hq)⟩

end SaddleEquiv

end ADMMOptimality

end Papers.arxiv_2307_00296
