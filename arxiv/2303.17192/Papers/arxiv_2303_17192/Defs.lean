module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "Sublinear Convergence
   Rates of Extragradient-Type Methods: A Survey on Classical and Recent Developments",
   arXiv:2303.17192, https://arxiv.org/abs/2303.17192. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Cohypomonotone
public import PaperLib.Optimization.MonotoneOperator.Fitzpatrick
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Basic Definitions, Monotonicity Extensions, and Forward–Backward Residual

Foundational definitions for the formalization of Quoc Tran-Dinh's survey *Sublinear Convergence
Rates of Extragradient-Type Methods: A Survey on Classical and Recent Developments*
(`arXiv:2303.17192v1`, Section 2), formulated on a real inner product or Hilbert space `H` using
canonical `MonotoneOperator` carriers (`ofFun`, `opAdd`, `zeroSet`, `setResolvent`, `resolvent`,
`graph`, `IsSetMonotone`, `IsMaximalMonotone`, `IsKCyclicallyMonotone`, `IsSetCohypomonotone`,
`IsWeakMintyAt`, `fbResidual`).

## Main declarations

- `Papers.arxiv_2303_17192.IsLipschitzOp`: $L$-Lipschitz continuity
  $\|F(x) - F(y)\| \le L \|x - y\|$ with real constant $L \ge 0$, avoiding `NNReal` coercion
  boilerplate in algebraic rate formulas.
- `Papers.arxiv_2303_17192.IsSetCoHypomonotone`, `Papers.arxiv_2303_17192.IsCoHypomonotone`:
  $\rho$-co-hypomonotonicity for set-valued operators $A : H \to \mathcal{P}(H)$ (abbreviating
  `MonotoneOperator.IsSetCohypomonotone`) and single-valued operators $F : H \to H$
  ($\langle u - v, x - y \rangle \ge -\rho \|u - v\|^2$).
- `Papers.arxiv_2303_17192.IsStarCoHypomonotoneAt` (abbreviating
  `MonotoneOperator.IsWeakMintyAt`), `Papers.arxiv_2303_17192.IsFunStarCoHypomonotoneAt`,
  `Papers.arxiv_2303_17192.IsFunStarMonotoneAt`: $\rho$-star co-hypomonotonicity and star
  monotonicity at a solution $x^\star \in \mathrm{zer}(\Phi)$ or $x^\star \in \mathrm{zer}(F)$.
- `Papers.arxiv_2303_17192.IsMaximalKCyclicallyMonotone`: maximal $k$-cyclic monotonicity,
  `isMaximalKCyclicallyMonotone_ofFun_id`, and closed-graph theorems
  (`IsMaximalKCyclicallyMonotone.isClosed_graph`, `isClosed_graph_of_isMaximalMonotone`).
- `Papers.arxiv_2303_17192.compositeOp`, `Papers.arxiv_2303_17192.fbResidual`: composite
  operator $\Phi = F + T$, forward–backward splitting residual mapping (abbreviating
  `MonotoneOperator.fbResidual`) $G_{\eta\Phi}(x) = \eta^{-1}(x - J_{\eta T}(x - \eta F(x)))$,
  its zero-set characterization, upper bound `norm_fbResidual_le`, and Lipschitz stability
  `fbResidual_sub_norm_le_of_nonexpansive`.
- Section 2.4 schemes: `Papers.arxiv_2303_17192.fwNEStep`,
  `Papers.arxiv_2303_17192.fwNESeq`, `Papers.arxiv_2303_17192.IsFBSStep`, and
  `Papers.arxiv_2303_17192.isFBSStep_iff_setResolvent`.
- Reusable inner-product, Young's inequality (`anchor_inner_young_le`), best-iterate averaging
  (`sum_Icc_one_eq_sum_range`), finite-dimensional Opial convergence
  (`tendsto_of_norm_sub_converges_tendsto_residual`), and joint-hypothesis witness
  (`defs_nonempty_witness`).

## Source correspondence

- `SurveyEG_March2023_V7.tex`, Section 2:
  - `\label{subsec:basic_concepts}`: monotonicity, $\rho$-co-hypomonotonicity, star-monotonicity,
    star-co-hypomonotonicity, $3$-cyclic monotonicity (via `IsKCyclicallyMonotone 3`) and maximal
    $k$-cyclic monotonicity (`IsMaximalKCyclicallyMonotone`), $L$-Lipschitz continuity, resolvents.
  - `\label{subsec:exact_and_approx_sols}`: equations `\label{eq:FB_residual}`,
    `\label{eq:FBR_bound2}`.
  - `\label{subsec:GD_FW_methods}`: gradient/forward scheme `\label{eq:FW4NE}` (`fwNEStep`,
    `fwNESeq`) and forward–backward splitting `\label{eq:FBS4NI}` (`IsFBSStep`,
    `isFBSStep_iff_setResolvent`).
-/

@[expose] public section

namespace Papers.arxiv_2303_17192

open Filter Set Topology
open scoped InnerProductSpace NNReal

section Lipschitz

variable {H : Type*} [NormedAddCommGroup H]

/-- A single-valued operator $F : H \to H$ is $L$-Lipschitz continuous on $H$ if
$\|F(x) - F(y)\| \le L \|x - y\|$ for all $x, y \in H$. -/
def IsLipschitzOp (L : ℝ) (F : H → H) : Prop :=
  ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖

/-- Definitional unfolding of `IsLipschitzOp`. -/
theorem isLipschitzOp_def (L : ℝ) (F : H → H) :
    IsLipschitzOp L F ↔ ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖ := Iff.rfl

/-- Unfolding characterization of `IsLipschitzOp`. -/
@[simp, grind =]
theorem isLipschitzOp_iff {L : ℝ} {F : H → H} :
    IsLipschitzOp L F ↔ ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖ := Iff.rfl

/-- Equivalence between `IsLipschitzOp L F` and Mathlib's `LipschitzWith` for `0 ≤ L`. -/
theorem isLipschitzOp_iff_lipschitzWith {L : ℝ} (hL : 0 ≤ L) {F : H → H} :
    IsLipschitzOp L F ↔ LipschitzWith (Real.toNNReal L) F := by
  rw [lipschitzWith_iff_dist_le_mul]
  simp only [isLipschitzOp_iff, dist_eq_norm, Real.coe_toNNReal L hL]

/-- Squared-norm bound from `IsLipschitzOp L F`. -/
theorem IsLipschitzOp.norm_sub_sq_le {L : ℝ} {F : H → H}
    (hF : IsLipschitzOp L F) (x y : H) :
    ‖F x - F y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
  have h1 := hF x y
  have h2 : 0 ≤ ‖F x - F y‖ := norm_nonneg _
  have h3 : ‖F x - F y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by nlinarith
  simpa [mul_pow] using h3

/-- Composite operator $\Phi = F + T$ represented canonically via `MonotoneOperator.opAdd` and
`MonotoneOperator.ofFun`. -/
abbrev compositeOp (F : H → H) (T : H → Set H) : H → Set H :=
  MonotoneOperator.opAdd (MonotoneOperator.ofFun F) T

/-- Membership in `compositeOp F T x` is equivalent to `∃ ξ ∈ T x, F x + ξ = w`. -/
theorem mem_compositeOp_iff {F : H → H} {T : H → Set H} {x w : H} :
    w ∈ compositeOp F T x ↔ ∃ ξ ∈ T x, F x + ξ = w := by
  simp only [compositeOp, MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff]
  exact ⟨fun ⟨_, h1, ξ, hξ, h2⟩ ↦ ⟨ξ, hξ, h1 ▸ h2⟩, fun ⟨ξ, hξ, h⟩ ↦ ⟨F x, rfl, ξ, hξ, h⟩⟩

/-- Zero-set membership for `compositeOp F T`: $x^\star \in \mathrm{zer}(F + T) \iff
-F(x^\star) \in T(x^\star)$. -/
theorem mem_zeroSet_compositeOp_iff {F : H → H} {T : H → Set H} {xStar : H} :
    xStar ∈ MonotoneOperator.zeroSet (compositeOp F T) ↔ -F xStar ∈ T xStar := by
  rw [MonotoneOperator.mem_zeroSet_iff, mem_compositeOp_iff]
  exact ⟨fun ⟨ξ, hξ, h⟩ ↦ by rwa [show -F xStar = ξ by rw [eq_neg_of_add_eq_zero_right h]],
    fun h ↦ ⟨-F xStar, h, add_neg_cancel _⟩⟩

end Lipschitz

section InnerProductDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ is $\rho$-co-hypomonotone if
$\langle u - v, x - y \rangle \ge -\rho \|u - v\|^2$ for all $(x, u), (y, v) \in \mathrm{gra}(A)$.
-/
abbrev IsSetCoHypomonotone (ρ : ℝ) (A : H → Set H) : Prop :=
  MonotoneOperator.IsSetCohypomonotone ρ A

/-- Definitional unfolding of `IsSetCoHypomonotone`. -/
theorem isSetCoHypomonotone_def (ρ : ℝ) (A : H → Set H) :
    IsSetCoHypomonotone ρ A ↔
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → -ρ * ‖u - v‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ :=
  MonotoneOperator.isSetCohypomonotone_def ρ A

/-- Unfolding characterization of `IsSetCoHypomonotone`. -/
theorem isSetCoHypomonotone_iff {ρ : ℝ} {A : H → Set H} :
    IsSetCoHypomonotone ρ A ↔
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → -ρ * ‖u - v‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ :=
  MonotoneOperator.isSetCohypomonotone_iff

/-- $0$-co-hypomonotonicity of a set-valued operator is equivalent to monotonicity. -/
theorem isSetCoHypomonotone_zero_iff {A : H → Set H} :
    IsSetCoHypomonotone 0 A ↔ MonotoneOperator.IsSetMonotone A :=
  MonotoneOperator.isSetCohypomonotone_zero_iff

/-- Every monotone set-valued operator is $\rho$-co-hypomonotone for any $\rho \ge 0$. -/
theorem isSetCoHypomonotone_of_isSetMonotone {ρ : ℝ} (hρ : 0 ≤ ρ) {A : H → Set H}
    (hA : MonotoneOperator.IsSetMonotone A) : IsSetCoHypomonotone ρ A :=
  hA.isSetCohypomonotone hρ

/-- A single-valued operator $F : H \to H$ is $\rho$-co-hypomonotone if
$\langle F(x) - F(y), x - y \rangle \ge -\rho \|F(x) - F(y)\|^2$ for all $x, y \in H$. -/
def IsCoHypomonotone (ρ : ℝ) (F : H → H) : Prop :=
  ∀ x y : H, -(ρ * ‖F x - F y‖ ^ 2) ≤ ⟪F x - F y, x - y⟫_ℝ

/-- Definitional unfolding of `IsCoHypomonotone`. -/
theorem isCoHypomonotone_def (ρ : ℝ) (F : H → H) :
    IsCoHypomonotone ρ F ↔ ∀ x y : H, -(ρ * ‖F x - F y‖ ^ 2) ≤ ⟪F x - F y, x - y⟫_ℝ := Iff.rfl

/-- Unfolding characterization of `IsCoHypomonotone`. -/
@[simp, grind =]
theorem isCoHypomonotone_iff {ρ : ℝ} {F : H → H} :
    IsCoHypomonotone ρ F ↔ ∀ x y : H, -(ρ * ‖F x - F y‖ ^ 2) ≤ ⟪F x - F y, x - y⟫_ℝ := Iff.rfl

/-- `IsCoHypomonotone ρ F` coincides with `IsSetCoHypomonotone ρ (MonotoneOperator.ofFun F)`. -/
theorem isCoHypomonotone_iff_isSetCoHypomonotone {ρ : ℝ} {F : H → H} :
    IsCoHypomonotone ρ F ↔ IsSetCoHypomonotone ρ (MonotoneOperator.ofFun F) := by
  simp only [isCoHypomonotone_iff, isSetCoHypomonotone_iff, MonotoneOperator.mem_ofFun_iff,
    neg_mul]
  exact ⟨fun h x y u v hu hv ↦ by subst hu; subst hv; exact h x y, fun h x y ↦ h rfl rfl⟩

/-- Every monotone single-valued operator is $\rho$-co-hypomonotone for any $\rho \ge 0$. -/
theorem isCoHypomonotone_of_isMonotoneOperator {ρ : ℝ} (hρ : 0 ≤ ρ) {F : H → H}
    (hF : IsMonotoneOperator F) : IsCoHypomonotone ρ F := by
  intro x y
  have hm : 0 ≤ ⟪F x - F y, x - y⟫_ℝ := hF x y
  have hsq : 0 ≤ ρ * ‖F x - F y‖ ^ 2 := mul_nonneg hρ (sq_nonneg _)
  linarith

/-- A set-valued operator $\Phi : H \to \mathcal{P}(H)$ is $\rho$-star co-hypomonotone at
$x^\star \in H$ if $\langle u, x - x^\star \rangle \ge -\rho \|u\|^2$ for all
$(x, u) \in \mathrm{gra}(\Phi)$. -/
abbrev IsStarCoHypomonotoneAt (ρ : ℝ) (Φ : H → Set H) (xStar : H) : Prop :=
  MonotoneOperator.IsWeakMintyAt ρ Φ xStar

/-- Definitional unfolding of `IsStarCoHypomonotoneAt`. -/
theorem isStarCoHypomonotoneAt_def (ρ : ℝ) (Φ : H → Set H) (xStar : H) :
    IsStarCoHypomonotoneAt ρ Φ xStar ↔
      ∀ ⦃x u : H⦄, u ∈ Φ x → -ρ * ‖u‖ ^ 2 ≤ ⟪u, x - xStar⟫_ℝ :=
  MonotoneOperator.isWeakMintyAt_def ρ Φ xStar

/-- Unfolding characterization of `IsStarCoHypomonotoneAt`. -/
theorem isStarCoHypomonotoneAt_iff {ρ : ℝ} {Φ : H → Set H} {xStar : H} :
    IsStarCoHypomonotoneAt ρ Φ xStar ↔
      ∀ ⦃x u : H⦄, u ∈ Φ x → -ρ * ‖u‖ ^ 2 ≤ ⟪u, x - xStar⟫_ℝ :=
  MonotoneOperator.isWeakMintyAt_iff

/-- A $\rho$-co-hypomonotone set-valued operator is $\rho$-star co-hypomonotone at every zero
$x^\star \in \mathrm{zer}(\Phi)$. -/
theorem IsSetCoHypomonotone.isStarCoHypomonotoneAt {ρ : ℝ} {Φ : H → Set H}
    (hΦ : IsSetCoHypomonotone ρ Φ) {xStar : H} (hx : xStar ∈ MonotoneOperator.zeroSet Φ) :
    IsStarCoHypomonotoneAt ρ Φ xStar :=
  MonotoneOperator.IsSetCohypomonotone.isWeakMintyAt hΦ hx

/-- A single-valued operator $F : H \to H$ is $\rho$-star co-hypomonotone at $x^\star$ if
$\langle F(x), x - x^\star \rangle \ge -\rho \|F(x)\|^2$ for all $x \in H$. -/
def IsFunStarCoHypomonotoneAt (ρ : ℝ) (F : H → H) (xStar : H) : Prop :=
  ∀ x : H, -(ρ * ‖F x‖ ^ 2) ≤ ⟪F x, x - xStar⟫_ℝ

/-- Definitional unfolding of `IsFunStarCoHypomonotoneAt`. -/
theorem isFunStarCoHypomonotoneAt_def (ρ : ℝ) (F : H → H) (xStar : H) :
    IsFunStarCoHypomonotoneAt ρ F xStar ↔
      ∀ x : H, -(ρ * ‖F x‖ ^ 2) ≤ ⟪F x, x - xStar⟫_ℝ := Iff.rfl

/-- Unfolding characterization of `IsFunStarCoHypomonotoneAt`. -/
@[simp, grind =]
theorem isFunStarCoHypomonotoneAt_iff {ρ : ℝ} {F : H → H} {xStar : H} :
    IsFunStarCoHypomonotoneAt ρ F xStar ↔
      ∀ x : H, -(ρ * ‖F x‖ ^ 2) ≤ ⟪F x, x - xStar⟫_ℝ := Iff.rfl

/-- A $\rho$-co-hypomonotone map $F : H \to H$ is $\rho$-star co-hypomonotone at every root
$F(x^\star) = 0$. -/
theorem IsCoHypomonotone.isFunStarCoHypomonotoneAt {ρ : ℝ} {F : H → H}
    (hF : IsCoHypomonotone ρ F) {xStar : H} (hx : F xStar = 0) :
    IsFunStarCoHypomonotoneAt ρ F xStar := by
  intro x
  simpa [hx] using hF x xStar

/-- A single-valued operator $F : H \to H$ is star-monotone at $x^\star$ (in the composite sense)
if $\langle F(x) - F(x^\star), x - x^\star \rangle \ge 0$ for all $x \in H$. -/
def IsFunStarMonotoneAt (F : H → H) (xStar : H) : Prop :=
  ∀ x : H, 0 ≤ ⟪F x - F xStar, x - xStar⟫_ℝ

/-- Definitional unfolding of `IsFunStarMonotoneAt`. -/
theorem isFunStarMonotoneAt_def (F : H → H) (xStar : H) :
    IsFunStarMonotoneAt F xStar ↔ ∀ x : H, 0 ≤ ⟪F x - F xStar, x - xStar⟫_ℝ := Iff.rfl

/-- Unfolding characterization of `IsFunStarMonotoneAt`. -/
@[simp, grind =]
theorem isFunStarMonotoneAt_iff {F : H → H} {xStar : H} :
    IsFunStarMonotoneAt F xStar ↔ ∀ x : H, 0 ≤ ⟪F x - F xStar, x - xStar⟫_ℝ := Iff.rfl

/-- Every monotone single-valued operator is star-monotone at every point $x^\star \in H$. -/
theorem isFunStarMonotoneAt_of_isMonotoneOperator {F : H → H} (hF : IsMonotoneOperator F)
    (xStar : H) : IsFunStarMonotoneAt F xStar := fun x ↦ hF x xStar

/-- Convenient 3-cyclic monotonicity inequality for three graph pairs $(x_1, u_1), (x_2, u_2),
(x_3, u_3) \in \mathrm{gra}(T)$:
$\langle u_1, x_1 - x_2 \rangle + \langle u_2, x_2 - x_3 \rangle + \langle u_3, x_3 - x_1 \rangle
\ge 0$. -/
theorem three_cyclic_ineq {T : H → Set H}
    (hT : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    {x₁ x₂ x₃ u₁ u₂ u₃ : H} (h₁ : u₁ ∈ T x₁) (h₂ : u₂ ∈ T x₂) (h₃ : u₃ ∈ T x₃) :
    0 ≤ ⟪u₁, x₁ - x₂⟫_ℝ + ⟪u₂, x₂ - x₃⟫_ℝ + ⟪u₃, x₃ - x₁⟫_ℝ := by
  have h := hT ![x₁, x₂, x₃] ![u₁, u₂, u₃] (fun i ↦ by fin_cases i <;> assumption)
  rw [Fin.sum_univ_three] at h
  change 0 ≤ ⟪x₁ - x₂, u₁⟫_ℝ + ⟪x₂ - x₃, u₂⟫_ℝ + ⟪x₃ - x₁, u₃⟫_ℝ at h
  rw [real_inner_comm (x₁ - x₂) u₁, real_inner_comm (x₂ - x₃) u₂,
    real_inner_comm (x₃ - x₁) u₃]
  exact h

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ is **maximally $k$-cyclically monotone**
(Section 2(b)) if it is $k$-cyclically monotone and its graph cannot be properly enlarged while
preserving $k$-cyclic monotonicity. -/
def IsMaximalKCyclicallyMonotone (k : ℕ) (A : H → Set H) : Prop :=
  MonotoneOperator.IsKCyclicallyMonotone k A ∧
    ∀ x u : H,
      MonotoneOperator.IsKCyclicallyMonotone k (fun y ↦ {v | v ∈ A y ∨ (y = x ∧ v = u)}) →
      u ∈ A x

/-- Definitional unfolding of `IsMaximalKCyclicallyMonotone`. -/
theorem isMaximalKCyclicallyMonotone_def (k : ℕ) (A : H → Set H) :
    IsMaximalKCyclicallyMonotone k A ↔
      MonotoneOperator.IsKCyclicallyMonotone k A ∧
        ∀ x u : H,
          MonotoneOperator.IsKCyclicallyMonotone k
            (fun y ↦ {v | v ∈ A y ∨ (y = x ∧ v = u)}) →
          u ∈ A x := Iff.rfl

/-- Unfolding characterization of `IsMaximalKCyclicallyMonotone`. -/
@[simp, grind =]
theorem isMaximalKCyclicallyMonotone_iff {k : ℕ} {A : H → Set H} :
    IsMaximalKCyclicallyMonotone k A ↔
      MonotoneOperator.IsKCyclicallyMonotone k A ∧
        ∀ x u : H,
          MonotoneOperator.IsKCyclicallyMonotone k
            (fun y ↦ {v | v ∈ A y ∨ (y = x ∧ v = u)}) →
          u ∈ A x := Iff.rfl

/-- Every maximally $k$-cyclically monotone operator has a closed graph in $H \times H$. -/
theorem IsMaximalKCyclicallyMonotone.isClosed_graph {k : ℕ} {A : H → Set H}
    (hA : IsMaximalKCyclicallyMonotone k A) : IsClosed (MonotoneOperator.graph A) := by
  classical
  rw [← isSeqClosed_iff_isClosed]
  intro p q hp hlim
  change q.2 ∈ A q.1
  refine hA.2 q.1 q.2 fun x u hx ↦ ?_
  let xseq : ℕ → Fin k → H := fun n i ↦ if x i = q.1 ∧ u i = q.2 then (p n).1 else x i
  let useq : ℕ → Fin k → H := fun n i ↦ if x i = q.1 ∧ u i = q.2 then (p n).2 else u i
  have hnonneg : ∀ n : ℕ, 0 ≤ ∑ i : Fin k,
      ⟪xseq n i - xseq n (MonotoneOperator.cyclicNext i), useq n i⟫_ℝ := fun n ↦
    hA.1 (xseq n) (useq n) fun i ↦ by
      by_cases hhit : x i = q.1 ∧ u i = q.2
      · simp only [xseq, useq, hhit, and_self, ite_true]; exact hp n
      · simp only [xseq, useq, hhit, ite_false]
        exact (hx i).elim id fun ⟨hxi, hui⟩ ↦ False.elim (hhit ⟨hxi, hui⟩)
  have hf : Tendsto (fun n ↦ (p n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hlim
  have hs : Tendsto (fun n ↦ (p n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hlim
  have hx_lim : ∀ i : Fin k, Tendsto (fun n ↦ xseq n i) atTop (𝓝 (x i)) := fun i ↦ by
    by_cases hhit : x i = q.1 ∧ u i = q.2
    · simpa only [xseq, hhit, and_self, ite_true, hhit.1] using hf
    · simp only [xseq, hhit, ite_false]; exact tendsto_const_nhds
  have hlim_sum : Tendsto (fun n : ℕ ↦
        ∑ i : Fin k, ⟪xseq n i - xseq n (MonotoneOperator.cyclicNext i), useq n i⟫_ℝ)
      atTop (𝓝 (∑ i : Fin k, ⟪x i - x (MonotoneOperator.cyclicNext i), u i⟫_ℝ)) := by
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hui_lim : Tendsto (fun n ↦ useq n i) atTop (𝓝 (u i)) := by
      by_cases hhit : x i = q.1 ∧ u i = q.2
      · simpa only [useq, hhit, and_self, ite_true, hhit.2] using hs
      · simp only [useq, hhit, ite_false]; exact tendsto_const_nhds
    exact ((hx_lim i).sub (hx_lim (MonotoneOperator.cyclicNext i))).inner hui_lim
  exact ge_of_tendsto hlim_sum (Eventually.of_forall hnonneg)

/-- Every maximally monotone operator has a closed graph in $H \times H$. -/
theorem isClosed_graph_of_isMaximalMonotone {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) : IsClosed (MonotoneOperator.graph A) := by
  rw [← isSeqClosed_iff_isClosed]
  intro p q hp hlim
  change q.2 ∈ A q.1
  refine hA.mem_of_monotone fun y v hv ↦ ?_
  have hcont : Continuous (fun r : H × H ↦ ⟪r.1 - y, r.2 - v⟫_ℝ) :=
    (continuous_fst.sub continuous_const).inner (continuous_snd.sub continuous_const)
  exact ge_of_tendsto ((hcont.tendsto q).comp hlim)
    (Eventually.of_forall fun n ↦ hA.isSetMonotone (hp n) hv)

/-- The identity operator `MonotoneOperator.ofFun id` is maximally $k$-cyclically monotone for
every $k \ge 2$. -/
theorem isMaximalKCyclicallyMonotone_ofFun_id (k : ℕ) (hk : 2 ≤ k) :
    IsMaximalKCyclicallyMonotone k (MonotoneOperator.ofFun (id : H → H)) := by
  refine ⟨MonotoneOperator.isKCyclicallyMonotone_ofFun_id k, fun x u haug ↦ ?_⟩
  have hmono := haug.isSetMonotone hk
  exact MonotoneOperator.isMaximalMonotone_ofFun_id.mem_of_monotone fun y v hv ↦
    hmono (Or.inr ⟨rfl, rfl⟩) (Or.inl hv)

/-- Forward–backward splitting residual mapping
$G_{\eta\Phi}(x) = \eta^{-1}(x - J_{\eta T}(x - \eta F(x)))$ (eq. `\label{eq:FB_residual}`). -/
noncomputable abbrev fbResidual (F : H → H) (T : H → Set H) (η : ℝ) (x : H) : H :=
  MonotoneOperator.fbResidual F (MonotoneOperator.resolvent T η) η x

/-- Definitional unfolding of `fbResidual`. -/
theorem fbResidual_def (F : H → H) (T : H → Set H) (η : ℝ) (x : H) :
    fbResidual F T η x = η⁻¹ • (x - MonotoneOperator.resolvent T η (x - η • F x)) :=
  MonotoneOperator.fbResidual_apply F (MonotoneOperator.resolvent T η) η x

/-- Zero characterization of the forward–backward residual for maximally monotone $T$ on a real
Hilbert space: $G_{\eta\Phi}(x^\star) = 0 \iff x^\star \in \mathrm{zer}(F + T)$. -/
theorem fbResidual_eq_zero_iff [CompleteSpace H] {F : H → H} {T : H → Set H}
    (hT : MonotoneOperator.IsMaximalMonotone T) {η : ℝ} (hη : 0 < η) {xStar : H} :
    fbResidual F T η xStar = 0 ↔ xStar ∈ MonotoneOperator.zeroSet (compositeOp F T) :=
  MonotoneOperator.fbResidual_eq_zero_iff_mem_zeroSet hη.ne'
    (hT.hasSingleValuedResolvent hη) xStar

/-- Upper bound `\label{eq:FBR_bound2}`: if $J_{\eta T}$ is single-valued and nonexpansive on $H$
(i.e. $1$-Lipschitz; in particular, whenever $T$ is maximally monotone), then
$\|G_{\eta\Phi}(x)\| \le \|F(x) + \xi\|$ for all $(x, \xi) \in \mathrm{gra}(T)$. -/
theorem norm_fbResidual_le_of_nonexpansive {F : H → H} {T : H → Set H} {η : ℝ} (hη : 0 < η)
    (hJ_single : ∀ u : H, (MonotoneOperator.setResolvent T η u).Subsingleton)
    (hJ_lip : ∀ u v : H,
      ‖MonotoneOperator.resolvent T η u - MonotoneOperator.resolvent T η v‖ ≤ ‖u - v‖)
    {x ξ : H} (hξ : ξ ∈ T x) :
    ‖fbResidual F T η x‖ ≤ ‖F x + ξ‖ := by
  rw [fbResidual_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη)]
  have hres_mem : MonotoneOperator.resolvent T η (x + η • ξ) ∈
      MonotoneOperator.setResolvent T η (x + η • ξ) :=
    MonotoneOperator.mem_setResolvent_iff.mpr
      (MonotoneOperator.resolvent_spec_of_exists ⟨x, ξ, hξ, rfl⟩)
  have hJ_inv : MonotoneOperator.resolvent T η (x + η • ξ) = x :=
    hJ_single (x + η • ξ) hres_mem (MonotoneOperator.mem_setResolvent_iff.mpr ⟨ξ, hξ, rfl⟩)
  have h2 := hJ_lip (x + η • ξ) (x - η • F x)
  rw [show (x + η • ξ) - (x - η • F x) = η • (F x + ξ) by rw [smul_add]; abel,
    norm_smul, Real.norm_eq_abs, abs_of_pos hη] at h2
  calc
    η⁻¹ * ‖x - MonotoneOperator.resolvent T η (x - η • F x)‖
      = η⁻¹ * ‖MonotoneOperator.resolvent T η (x + η • ξ) -
          MonotoneOperator.resolvent T η (x - η • F x)‖ := by rw [hJ_inv]
    _ ≤ η⁻¹ * (η * ‖F x + ξ‖) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hη.le)
    _ = ‖F x + ξ‖ := by rw [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul]

/-- Lipschitz continuity of the forward–backward residual $G_{\eta\Phi}$ when $F$ is
$L$-Lipschitz and $J_{\eta T}$ is nonexpansive:
$\|G_{\eta\Phi}(u) - G_{\eta\Phi}(v)\| \le (2/\eta + L) \|u - v\|$. -/
theorem fbResidual_sub_norm_le_of_nonexpansive {F : H → H} {T : H → Set H} {L η : ℝ}
    (hF_lip : IsLipschitzOp L F) (hη : 0 < η)
    (hJ_lip : ∀ u v : H,
      ‖MonotoneOperator.resolvent T η u - MonotoneOperator.resolvent T η v‖ ≤ ‖u - v‖)
    (u v : H) :
    ‖fbResidual F T η u - fbResidual F T η v‖ ≤ (2 / η + L) * ‖u - v‖ := by
  rw [fbResidual_def, fbResidual_def, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hη)]
  have hdiff : (u - MonotoneOperator.resolvent T η (u - η • F u)) -
        (v - MonotoneOperator.resolvent T η (v - η • F v)) =
      (u - v) - (MonotoneOperator.resolvent T η (u - η • F u) -
        MonotoneOperator.resolvent T η (v - η • F v)) := by abel
  rw [hdiff]
  have h1 := norm_sub_le (u - v) (MonotoneOperator.resolvent T η (u - η • F u) -
    MonotoneOperator.resolvent T η (v - η • F v))
  have h2 := hJ_lip (u - η • F u) (v - η • F v)
  rw [show (u - η • F u) - (v - η • F v) = (u - v) - η • (F u - F v) by rw [smul_sub]; abel] at h2
  have h4 := norm_sub_le (u - v) (η • (F u - F v))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη] at h4
  have h5 := hF_lip u v
  have h6 : ‖(u - v) - (MonotoneOperator.resolvent T η (u - η • F u) -
      MonotoneOperator.resolvent T η (v - η • F v))‖ ≤ (2 + η * L) * ‖u - v‖ := by nlinarith
  exact (mul_le_mul_of_nonneg_left h6 (inv_nonneg.mpr hη.le)).trans_eq (by field_simp [hη.ne'])

/-- Specialization of `\label{eq:FBR_bound2}` to maximally monotone $T$ on a real Hilbert space:
$\|G_{\eta\Phi}(x)\| \le \|F(x) + \xi\|$ for all $(x, \xi) \in \mathrm{gra}(T)$ and $\eta > 0$. -/
theorem norm_fbResidual_le [CompleteSpace H] {F : H → H} {T : H → Set H}
    (hT : MonotoneOperator.IsMaximalMonotone T) {η : ℝ} (hη : 0 < η)
    {x ξ : H} (hξ : ξ ∈ T x) :
    ‖fbResidual F T η x‖ ≤ ‖F x + ξ‖ :=
  MonotoneOperator.norm_fbResidual_le_norm_of_mem hη (hT.hasSingleValuedResolvent hη)
    (hT.isFirmlyNonexpansive_resolvent hη).lipschitzWith_one
    (mem_compositeOp_iff.mpr ⟨ξ, hξ, rfl⟩)

/-! ### Reusable Inner-Product and Young's Inequality Helpers -/

/-- Weighted Young's inequality for vectors in a real inner product space:
$2 \langle a, b \rangle \le \gamma \|a\|^2 + \gamma^{-1} \|b\|^2$ for any $\gamma > 0$. -/
theorem two_inner_le_young {γ : ℝ} (hγ : 0 < γ) (a b : H) :
    2 * ⟪a, b⟫_ℝ ≤ γ * ‖a‖ ^ 2 + ‖b‖ ^ 2 / γ := by
  have hcs := abs_real_inner_le_norm a b
  have hle : ⟪a, b⟫_ℝ ≤ ‖a‖ * ‖b‖ := (le_abs_self _).trans hcs
  have hsq : 0 ≤ (γ * ‖a‖ - ‖b‖) ^ 2 := sq_nonneg _
  have hmul : 0 ≤ γ * (γ * ‖a‖ ^ 2 + ‖b‖ ^ 2 / γ - 2 * (‖a‖ * ‖b‖)) := by
    have : γ * (γ * ‖a‖ ^ 2 + ‖b‖ ^ 2 / γ - 2 * (‖a‖ * ‖b‖)) = (γ * ‖a‖ - ‖b‖) ^ 2 := by
      field_simp [hγ.ne']; ring
    rw [this]; exact hsq
  have hdiv : 0 ≤ γ * ‖a‖ ^ 2 + ‖b‖ ^ 2 / γ - 2 * (‖a‖ * ‖b‖) :=
    nonneg_of_mul_nonneg_right hmul hγ
  linarith

/-- Weighted norm-square triangle inequality:
$\|a + b\|^2 \le (1 + t) \|a\|^2 + (1 + t^{-1}) \|b\|^2$ for any $t > 0$. -/
theorem norm_add_sq_le_young {t : ℝ} (ht : 0 < t) (a b : H) :
    ‖a + b‖ ^ 2 ≤ (1 + t) * ‖a‖ ^ 2 + (1 + 1 / t) * ‖b‖ ^ 2 := by
  rw [norm_add_sq_real]
  have hy := two_inner_le_young ht a b
  have hrew : (1 + 1 / t) * ‖b‖ ^ 2 = ‖b‖ ^ 2 + ‖b‖ ^ 2 / t := by field_simp [ht.ne']
  linarith

/-- Anchor-splitting inner-product bound for Halpern / anchored schemes: for any $c > 0$,
$b \in \mathbb{R}$, and $w, x_0, x, x^\star \in H$,
$-b \langle w, x - x_0 \rangle \le \frac{c b^2}{4} \|w\|^2 + \frac{1}{c} \|x_0 - x^\star\|^2
- b \langle w, x - x^\star \rangle$. -/
theorem anchor_inner_young_le {c b : ℝ} (hc : 0 < c) (w x₀ x xStar : H) :
    -(b * ⟪w, x - x₀⟫_ℝ) ≤
      c * b ^ 2 / 4 * ‖w‖ ^ 2 + 1 / c * ‖x₀ - xStar‖ ^ 2 - b * ⟪w, x - xStar⟫_ℝ := by
  have hsplit : ⟪w, x - x₀⟫_ℝ = ⟪w, x - xStar⟫_ℝ - ⟪w, x₀ - xStar⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  have hmul : b * ⟪w, x - x₀⟫_ℝ = b * ⟪w, x - xStar⟫_ℝ - b * ⟪w, x₀ - xStar⟫_ℝ := by
    rw [hsplit]; ring
  have hy := two_inner_le_young hc ((b / 2) • w) (x₀ - xStar)
  rw [real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hy
  have halg1 : 2 * (b / 2 * ⟪w, x₀ - xStar⟫_ℝ) = b * ⟪w, x₀ - xStar⟫_ℝ := by ring
  have halg2 : c * ((b / 2) ^ 2 * ‖w‖ ^ 2) + ‖x₀ - xStar‖ ^ 2 / c =
      c * b ^ 2 / 4 * ‖w‖ ^ 2 + 1 / c * ‖x₀ - xStar‖ ^ 2 := by ring
  linarith

/-- Symmetric polarization identity:
$2 \langle a - b, c - b \rangle = \|a - b\|^2 + \|c - b\|^2 - \|c - a\|^2$. -/
theorem two_inner_sub_sub_eq (a b c : H) :
    2 * ⟪a - b, c - b⟫_ℝ = ‖a - b‖ ^ 2 + ‖c - b‖ ^ 2 - ‖c - a‖ ^ 2 := by
  have h : ‖c - a‖ ^ 2 = ‖(c - b) - (a - b)‖ ^ 2 := by congr 1; abel_nf
  rw [norm_sub_sq_real (c - b) (a - b), real_inner_comm (a - b) (c - b)] at h
  linarith

/-- Squared-norm expansion around a reference point:
$\|x_{k+1} - z\|^2 = \|x_k - z\|^2 + 2 \langle x_{k+1} - x_k, x_{k+1} - z \rangle
- \|x_{k+1} - x_k\|^2$. -/
theorem norm_sub_sq_step (x xNext z : H) :
    ‖xNext - z‖ ^ 2 = ‖x - z‖ ^ 2 + 2 * ⟪xNext - x, xNext - z⟫_ℝ - ‖xNext - x‖ ^ 2 := by
  have h : ‖x - z‖ ^ 2 = ‖(xNext - z) - (xNext - x)‖ ^ 2 := by congr 1; abel_nf
  rw [norm_sub_sq_real (xNext - z) (xNext - x), real_inner_comm (xNext - x) (xNext - z)] at h
  linarith

end InnerProductDefs

section Averages

/-- Best-iterate average bound: if $\sum_{l=0}^{k} a_l \le B$, then
$\exists l \le k,\, a_l \le \frac{1}{k+1}\sum_{l=0}^k a_l \le \frac{B}{k+1}$. -/
theorem exists_le_avg_of_sum_le {a : ℕ → ℝ} {B : ℝ} (k : ℕ)
    (hsum : ∑ l ∈ Finset.range (k + 1), a l ≤ B) :
    ∃ l ∈ Finset.range (k + 1),
      a l ≤ (∑ j ∈ Finset.range (k + 1), a j) / ((k : ℝ) + 1) ∧
      (∑ j ∈ Finset.range (k + 1), a j) / ((k : ℝ) + 1) ≤ B / ((k : ℝ) + 1) := by
  have hne : (Finset.range (k + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image (Finset.range (k + 1)) a hne
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hcard : ((Finset.range (k + 1)).card : ℝ) = (k : ℝ) + 1 := by
    simp [Finset.card_range]
  have hle_sum : ((k : ℝ) + 1) * a l ≤ ∑ j ∈ Finset.range (k + 1), a j := by
    calc
      ((k : ℝ) + 1) * a l = ∑ _j ∈ Finset.range (k + 1), a l := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ j ∈ Finset.range (k + 1), a j := Finset.sum_le_sum fun j hj ↦ hmin j hj
  refine ⟨l, hl, (le_div_iff₀ hkpos).mpr (by linarith), div_le_div_of_nonneg_right hsum hkpos.le⟩

/-- Shifted best-iterate average bound: if $\sum_{l=1}^{k+1} a_l \le B$, then
$\exists l \in \{1, \dots, k+1\},\, a_l \le \frac{1}{k+1}\sum_{l=1}^{k+1} a_l \le
\frac{B}{k+1}$. -/
theorem exists_le_avg_of_sum_Icc_le {a : ℕ → ℝ} {B : ℝ} (k : ℕ)
    (hsum : ∑ l ∈ Finset.Icc 1 (k + 1), a l ≤ B) :
    ∃ l ∈ Finset.Icc 1 (k + 1),
      a l ≤ (∑ j ∈ Finset.Icc 1 (k + 1), a j) / ((k : ℝ) + 1) ∧
      (∑ j ∈ Finset.Icc 1 (k + 1), a j) / ((k : ℝ) + 1) ≤ B / ((k : ℝ) + 1) := by
  have hne : (Finset.Icc 1 (k + 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos k⟩⟩
  obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 (k + 1)) a hne
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hcard : ((Finset.Icc 1 (k + 1)).card : ℝ) = (k : ℝ) + 1 := by
    simp [Nat.card_Icc]
  have hle_sum : ((k : ℝ) + 1) * a l ≤ ∑ j ∈ Finset.Icc 1 (k + 1), a j := by
    calc
      ((k : ℝ) + 1) * a l = ∑ _j ∈ Finset.Icc 1 (k + 1), a l := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ j ∈ Finset.Icc 1 (k + 1), a j := Finset.sum_le_sum fun j hj ↦ hmin j hj
  refine ⟨l, hl, (le_div_iff₀ hkpos).mpr (by linarith), div_le_div_of_nonneg_right hsum hkpos.le⟩

/-- Index shift `∑ l ∈ Finset.Icc 1 n, f l = ∑ m ∈ Finset.range n, f (m + 1)`. -/
theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ l ∈ Finset.Icc 1 n, f l = ∑ m ∈ Finset.range n, f (m + 1) := by
  have heq : Finset.Icc 1 n = (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext l
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨l - 1, by omega, by omega⟩, fun ⟨m, _, hm⟩ ↦ by subst hm; omega⟩
  rw [heq, Finset.sum_map]
  rfl

/-- Telescoping bound: if `V (l + 1) ≤ V l - d l` for all `l`, then
`∑ l ∈ Finset.range n, d l ≤ V 0 - V n`. -/
theorem sum_le_sub_of_step_le {V d : ℕ → ℝ} (hstep : ∀ l, V (l + 1) ≤ V l - d l) (n : ℕ) :
    ∑ l ∈ Finset.range n, d l ≤ V 0 - V n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm := hstep m
    linarith

/-- Nonnegative telescoping sequence yields `Tendsto d atTop (𝓝 0)`. -/
theorem tendsto_zero_of_sum_range_le {d : ℕ → ℝ} {B : ℝ}
    (hd : ∀ l, 0 ≤ d l) (hsum : ∀ n, ∑ l ∈ Finset.range n, d l ≤ B) :
    Tendsto d atTop (𝓝 0) :=
  (summable_of_sum_range_le hd hsum).tendsto_atTop_zero

end Averages

section FiniteDimConvergence

/-- Strong convergence in finite-dimensional real inner product spaces via Opial's argument:
if `T` has a closed graph in $H \times H$, `F` is `L`-Lipschitz, `zer(F + T)` is nonempty,
`‖u k - z‖²` converges for every `z ∈ zer(F + T)`, `‖u k - p k‖ → 0`, `w k ∈ T (p k)`, and
`‖F (p k) + w k‖ → 0`, then `u k` converges strongly to a unique `xBar ∈ zer(F + T)`. -/
theorem tendsto_of_norm_sub_converges_tendsto_residual
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {F : H → H} {T : H → Set H} {L : ℝ}
    (hT_closed : IsClosed (MonotoneOperator.graph T)) (hF_lip : IsLipschitzOp L F)
    (hne : (MonotoneOperator.zeroSet (compositeOp F T)).Nonempty)
    {u p w : ℕ → H}
    (hnorm : ∀ z ∈ MonotoneOperator.zeroSet (compositeOp F T),
      ∃ l : ℝ, Tendsto (fun k ↦ ‖u k - z‖ ^ 2) atTop (𝓝 l))
    (hup : Tendsto (fun k ↦ ‖u k - p k‖) atTop (𝓝 0))
    (hw : ∀ k, w k ∈ T (p k))
    (hres : Tendsto (fun k ↦ ‖F (p k) + w k‖) atTop (𝓝 0)) :
    ∃! xBar : H, xBar ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧ Tendsto u atTop (𝓝 xBar) := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨l₀, hl₀⟩ := hnorm z₀ hz₀
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hl₀.eventually (Iio_mem_nhds (lt_add_one l₀)))
  let B : ℝ := max (l₀ + 1)
    ((Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
      fun k ↦ ‖u k - z₀‖ ^ 2)
  have hsq_le : ∀ k, ‖u k - z₀‖ ^ 2 ≤ B := fun k ↦ by
    by_cases hk : K ≤ k
    · exact le_max_of_le_left (hK k hk).le
    · exact le_max_of_le_right (Finset.le_sup' (fun j ↦ ‖u j - z₀‖ ^ 2)
        (Finset.mem_range.mpr (by omega)))
  have hmem_ball : ∀ k, u k ∈ Metric.closedBall z₀ (1 + B) := fun k ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    nlinarith [hsq_le k, sq_nonneg (‖u k - z₀‖ - 1), norm_nonneg (u k - z₀)]
  have hcluster : ∀ ⦃φ : ℕ → ℕ⦄ ⦃z : H⦄, Tendsto φ atTop atTop →
      Tendsto (fun k ↦ u (φ k)) atTop (𝓝 z) → z ∈ MonotoneOperator.zeroSet (compositeOp F T) := by
    intro φ z hφ huφ
    have hp_strong : Tendsto (fun k ↦ p (φ k)) atTop (𝓝 z) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using (hup.comp hφ).add (tendsto_iff_norm_sub_tendsto_zero.mp huφ))
      rw [show p (φ k) - z = -(u (φ k) - p (φ k)) + (u (φ k) - z) by abel]
      exact (norm_add_le _ _).trans (by rw [norm_neg])
    have hF_tend : Tendsto (fun k ↦ F (p (φ k))) atTop (𝓝 (F z)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hF_lip (p (φ k)) z)
        (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hp_strong).const_mul L)
    have hsum_zero : Tendsto (fun k ↦ F (p (φ k)) + w (φ k)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (hres.comp hφ)
    have hw_tend : Tendsto (fun k ↦ w (φ k)) atTop (𝓝 (-F z)) := by
      simpa [add_sub_cancel_left, zero_sub] using hsum_zero.sub hF_tend
    exact mem_zeroSet_compositeOp_iff.mpr <| hT_closed.mem_of_tendsto
      (hp_strong.prodMk_nhds hw_tend) (Eventually.of_forall fun k ↦ hw (φ k))
  have huniq_cl : ∀ ⦃φ ψ : ℕ → ℕ⦄ ⦃z₁ z₂ : H⦄,
      Tendsto φ atTop atTop → Tendsto ψ atTop atTop →
      z₁ ∈ MonotoneOperator.zeroSet (compositeOp F T) →
      z₂ ∈ MonotoneOperator.zeroSet (compositeOp F T) →
      Tendsto (fun k ↦ u (φ k)) atTop (𝓝 z₁) →
      Tendsto (fun k ↦ u (ψ k)) atTop (𝓝 z₂) → z₁ = z₂ := by
    intro φ ψ z₁ z₂ hφ hψ hz₁ hz₂ huφ huψ
    obtain ⟨l₁, hl₁⟩ := hnorm z₁ hz₁; obtain ⟨l₂, hl₂⟩ := hnorm z₂ hz₂
    have hdiff := hl₁.sub hl₂
    have hid : ∀ v : H, ‖v - z₁‖ ^ 2 - ‖v - z₂‖ ^ 2 =
        ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, v⟫_ℝ := fun v ↦ by
      rw [norm_sub_sq_real v z₁, norm_sub_sq_real v z₂, inner_sub_left,
        real_inner_comm v z₁, real_inner_comm v z₂]; ring
    have hcont : Continuous (fun v : H ↦ ⟪z₁ - z₂, v⟫_ℝ) := continuous_const.inner continuous_id
    have heq₁ : l₁ - l₂ = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ :=
      tendsto_nhds_unique (hdiff.comp hφ) ((tendsto_const_nhds.sub
        (((hcont.tendsto z₁).comp huφ).const_mul 2)).congr fun k ↦ (hid (u (φ k))).symm)
    have heq₂ : l₁ - l₂ = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ :=
      tendsto_nhds_unique (hdiff.comp hψ) ((tendsto_const_nhds.sub
        (((hcont.tendsto z₂).comp huψ).const_mul 2)).congr fun k ↦ (hid (u (ψ k))).symm)
    have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  have hcomp : IsCompact (Metric.closedBall z₀ (1 + B)) := isCompact_closedBall z₀ (1 + B)
  obtain ⟨xBar, -, σ₀, hσ₀, huσ₀⟩ := hcomp.tendsto_subseq hmem_ball
  have hxBar_mem : xBar ∈ MonotoneOperator.zeroSet (compositeOp F T) :=
    hcluster hσ₀.tendsto_atTop huσ₀
  have hfull : Tendsto u atTop (𝓝 xBar) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨z, -, τ, hτ, huντ⟩ := hcomp.tendsto_subseq (fun k ↦ hmem_ball (ν k))
    have hψ : Tendsto (fun k ↦ ν (τ k)) atTop atTop := hν.comp hτ.tendsto_atTop
    have hz_eq := huniq_cl hψ hσ₀.tendsto_atTop (hcluster hψ huντ) hxBar_mem huντ huσ₀
    exact ⟨τ, hz_eq ▸ huντ⟩
  exact ⟨xBar, ⟨hxBar_mem, hfull⟩, fun _ hy' ↦ tendsto_nhds_unique hy'.2 hfull⟩

end FiniteDimConvergence

/-! ### Section 2.4 Gradient/Forward and Forward–Backward Splitting Schemes -/

section ForwardBackwardSchemes

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- One step of the gradient/forward scheme: $x^+ = x - \eta F(x)$. -/
def fwNEStep (F : H → H) (η : ℝ) (x : H) : H := x - η • F x

/-- Definitional unfolding of `fwNEStep`. -/
theorem fwNEStep_def (F : H → H) (η : ℝ) (x : H) : fwNEStep F η x = x - η • F x := rfl

/-- Iterates $x^k$ of the gradient/forward scheme starting at $x^0$. -/
def fwNESeq (F : H → H) (η : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => fwNEStep F η (fwNESeq F η x₀ k)

/-- Definitional unfolding of `fwNESeq`. -/
theorem fwNESeq_def (F : H → H) (η : ℝ) (x₀ : H) (k : ℕ) :
    fwNESeq F η x₀ k = match k with
      | 0 => x₀
      | m + 1 => fwNEStep F η (fwNESeq F η x₀ m) := by cases k <;> rfl

/-- Base iterate of `fwNESeq`. -/
@[simp] theorem fwNESeq_zero (F : H → H) (η : ℝ) (x₀ : H) : fwNESeq F η x₀ 0 = x₀ := rfl

/-- Successor step of `fwNESeq`. -/
@[simp] theorem fwNESeq_succ (F : H → H) (η : ℝ) (x₀ : H) (k : ℕ) :
    fwNESeq F η x₀ (k + 1) = fwNESeq F η x₀ k - η • F (fwNESeq F η x₀ k) := rfl

/-- One step of the forward–backward splitting scheme:
$\xi^+ \in T(x^+)$ and $x^+ = x - \eta (F(x) + \xi^+)$. -/
def IsFBSStep (F : H → H) (T : H → Set H) (η : ℝ) (x xNext ξNext : H) : Prop :=
  ξNext ∈ T xNext ∧ xNext = x - η • (F x + ξNext)

/-- Definitional unfolding of `IsFBSStep`. -/
theorem isFBSStep_def (F : H → H) (T : H → Set H) (η : ℝ) (x xNext ξNext : H) :
    IsFBSStep F T η x xNext ξNext ↔
      ξNext ∈ T xNext ∧ xNext = x - η • (F x + ξNext) := Iff.rfl

/-- Equivalence with `\label{eq:FBS4NI}`: `(∃ ξNext, IsFBSStep F T η x xNext ξNext)` iff
$x^+ \in J_{\eta T}(x - \eta F(x))$. -/
theorem isFBSStep_iff_setResolvent {F : H → H} {T : H → Set H} {η : ℝ} {x xNext : H} :
    (∃ ξNext, IsFBSStep F T η x xNext ξNext) ↔
      xNext ∈ MonotoneOperator.setResolvent T η (x - η • F x) := by
  simp only [isFBSStep_def, MonotoneOperator.mem_setResolvent_iff]
  refine ⟨fun ⟨ξ, hξ, hx⟩ ↦ ⟨ξ, hξ, by rw [hx, smul_add]; abel⟩, fun ⟨ξ, hξ, hx⟩ ↦ ?_⟩
  exact ⟨ξ, hξ, by rw [eq_sub_of_add_eq hx, smul_add]; abel⟩

end ForwardBackwardSchemes

section Witnesses

/-- Unconditional non-degenerate joint-hypothesis witness on `ℝ` for `Defs.lean`. -/
theorem defs_nonempty_witness :
    let F : ℝ → ℝ := id; let T : ℝ → Set ℝ := MonotoneOperator.ofFun id
    let η : ℝ := 1; let xStar : ℝ := 0; let x₀ : ℝ := 1
    let u : ℕ → ℝ := fwNESeq F (1 / 2) x₀
    let p : ℕ → ℝ := fun k ↦ u (k + 1); let w : ℕ → ℝ := p
    x₀ ≠ 0 ∧ u 0 = x₀ ∧ (∀ k, u k ≠ p k) ∧
    IsLipschitzOp 1 F ∧ IsMaximalKCyclicallyMonotone 3 T ∧
    MonotoneOperator.IsMaximalMonotone T ∧ IsSetCoHypomonotone 0 (compositeOp F T) ∧
    IsStarCoHypomonotoneAt 0 (compositeOp F T) xStar ∧ IsFunStarMonotoneAt F xStar ∧
    xStar ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    fbResidual F T η xStar = 0 ∧ fbResidual F T η x₀ ≠ 0 ∧ IsFBSStep F T η x₀ xStar 0 ∧
    IsClosed (MonotoneOperator.graph T) ∧ (MonotoneOperator.zeroSet (compositeOp F T)).Nonempty ∧
    (∀ z ∈ MonotoneOperator.zeroSet (compositeOp F T),
      ∃ l : ℝ, Tendsto (fun k ↦ ‖u k - z‖ ^ 2) atTop (𝓝 l)) ∧
    Tendsto (fun k ↦ ‖u k - p k‖) atTop (𝓝 0) ∧ (∀ k, w k ∈ T (p k)) ∧
    Tendsto (fun k ↦ ‖F (p k) + w k‖) atTop (𝓝 0) := by
  intro F T η xStar x₀ u p w
  have hu_eq : ∀ k, u k = (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ m ih => dsimp only [u] at ih ⊢; rw [fwNESeq_succ, ih]; simp [F]; ring
  have hT_cyc : IsMaximalKCyclicallyMonotone 3 T :=
    isMaximalKCyclicallyMonotone_ofFun_id 3 (by norm_num)
  have hT_max : MonotoneOperator.IsMaximalMonotone T := MonotoneOperator.isMaximalMonotone_ofFun_id
  have hΦ_mono : MonotoneOperator.IsSetMonotone (compositeOp F T) := by
    rw [compositeOp, MonotoneOperator.opAdd_ofFun, MonotoneOperator.isSetMonotone_ofFun_iff]
    intro x y; simp only [F, id_eq, RCLike.inner_apply, conj_trivial]; nlinarith [sq_nonneg (x - y)]
  have hΦ_chm : IsSetCoHypomonotone 0 (compositeOp F T) :=
    isSetCoHypomonotone_of_isSetMonotone le_rfl hΦ_mono
  have hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T) :=
    mem_zeroSet_compositeOp_iff.mpr (by simp [F, T, xStar])
  have hhalf : Tendsto (fun k ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨by norm_num [x₀], rfl, fun k ↦ ?_, fun x y ↦ by simp [F], hT_cyc, hT_max, hΦ_chm,
    hΦ_chm.isStarCoHypomonotoneAt hxStar, fun x ↦ by simp [F, xStar, sq_nonneg x], hxStar,
    (fbResidual_eq_zero_iff hT_max zero_lt_one).mpr hxStar, ?_,
    ⟨rfl, by norm_num [F, η, x₀, xStar]⟩, hT_cyc.isClosed_graph, ⟨xStar, hxStar⟩, ?_, ?_,
    fun _ ↦ rfl, ?_⟩
  · dsimp only [p]; rw [hu_eq, hu_eq]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    linarith [show (1 / 2 : ℝ) ^ k = 2 * (1 / 2 : ℝ) ^ (k + 1) by ring]
  · intro h0
    have hz := (fbResidual_eq_zero_iff hT_max zero_lt_one).mp h0
    rw [mem_zeroSet_compositeOp_iff, MonotoneOperator.mem_ofFun_iff] at hz
    norm_num [F, x₀] at hz
  · intro z hz
    rw [mem_zeroSet_compositeOp_iff, MonotoneOperator.mem_ofFun_iff] at hz
    have hz0 : z = 0 := by linarith [show F z = z from rfl, show id z = z from rfl]
    subst hz0
    refine ⟨0, ?_⟩
    have hrew : (fun k ↦ ‖u k - 0‖ ^ 2) = fun k ↦ (1 / 4 : ℝ) ^ k := funext fun k ↦ by
      rw [sub_zero, hu_eq, Real.norm_of_nonneg (by positivity), ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hrew]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  · have hrew : (fun k ↦ ‖u k - p k‖) = fun k ↦ (1 / 2 : ℝ) ^ (k + 1) := funext fun k ↦ by
      dsimp only [p]; rw [hu_eq, hu_eq]
      rw [show (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1) by ring,
        Real.norm_of_nonneg (by positivity)]
    rw [hrew]; exact hhalf.comp (tendsto_add_atTop_nat 1)
  · have hrew : (fun k ↦ ‖F (p k) + w k‖) = fun k ↦ 2 * (1 / 2 : ℝ) ^ (k + 1) := funext fun k ↦ by
      dsimp only [F, id_eq, w, p]; rw [hu_eq]
      rw [show (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) = 2 * (1 / 2 : ℝ) ^ (k + 1) by ring,
        Real.norm_of_nonneg (by positivity)]
    rw [hrew]; simpa using (hhalf.comp (tendsto_add_atTop_nat 1)).const_mul 2

end Witnesses

end Papers.arxiv_2303_17192
