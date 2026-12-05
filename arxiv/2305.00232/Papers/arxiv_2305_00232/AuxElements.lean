module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernd Hofmann, Chantal Klinkhammer, Robert Plato, "New results for variational regularization with
oversmoothing penalty term in Banach spaces", arXiv:2305.00232 (v1),
https://arxiv.org/abs/2305.00232. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.PositiveTypeOperator.Regularization
public import Papers.arxiv_2305_00232.Assumptions
public import Papers.arxiv_2305_00232.LowOrderPrep

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Linear Regularization Families and Auxiliary Elements

This module formalizes Sections 7.1, 7.2, and 7.4 (`\label{sec:verifications}` and
`\label{auxels}`) of `arXiv:2305.00232v1` on the canonical `ContinuousLinearMap.PosTypeRegFamily`
API from `PaperLib.Analysis.PositiveTypeOperator.Regularization`:

* Existence of an explicit linear regularization family with saturation `1 + A.a ≤ p₀` via
  $m$-step iterated Lavrentiev regularization (`m = ⌊1 + A.a⌋₊ + 1`), together with paper-level
  links to Lemmas `\ref{th:auxel_0}`, `\ref{th:low-order-rate}`, and `\ref{th:low-order-rate-b}`.
* Auxiliary elements `u_{aux,β} = ubar + R_β G (u† - ubar) = u† - S_β (u† - ubar)`
  (`\eqref{eq:uaux-def}`) and the three scale functions `g₁`, `g₂`, `g₃`
  (`\eqref{eq:auxel-a}`--`\eqref{eq:auxel-c}`).
* Lemma `\ref{th:auxel_1}`: uniform boundedness of `g₁, g₂, g₃` on `(0, ∞)`, convergence to `0`
  when `u† ∈ closure (range G)`, Hölder rates `O(β^p)` when `u† ∈ X_p` (`0 < p ≤ 1`), and
  logarithmic rates `O(φ(β))` when `u† ∈ D(log G)`.
* Lemma `\ref{th:auxel_2}`: asymptotic error bounds under explicit parameter choices
  `β^*(δ)` in the no-smoothness, Hölder, and low-order regimes, together with eventual membership
  `u_{aux,β} ∈ DF ∩ range G`.

All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_00232.exists_posTypeRegFamily_ge`,
  `Papers.arxiv_2305_00232.auxel_0_bound`,
  `Papers.arxiv_2305_00232.low_order_rate_residual`,
  `Papers.arxiv_2305_00232.low_order_rate_regOp`.
* `Papers.arxiv_2305_00232.auxElem`, `Papers.arxiv_2305_00232.auxElem_def`,
  `Papers.arxiv_2305_00232.auxElem_sub_ubar`,
  `Papers.arxiv_2305_00232.auxElem_eq_u_dag_sub_residual`,
  `Papers.arxiv_2305_00232.auxElem_sub_u_dag`,
  `Papers.arxiv_2305_00232.auxElem_sub_ubar_mem_range`,
  `Papers.arxiv_2305_00232.auxElem_mem_range`.
* `Papers.arxiv_2305_00232.auxG1`, `Papers.arxiv_2305_00232.auxG2`,
  `Papers.arxiv_2305_00232.auxG3` with `_def`, `_nonneg`, `_eq`, and scale-norm identities.
* `Papers.arxiv_2305_00232.auxG_bounded`, `Papers.arxiv_2305_00232.auxG1_tendsto_zero`,
  `Papers.arxiv_2305_00232.auxG2_tendsto_zero`, `Papers.arxiv_2305_00232.auxG3_tendsto_zero`,
  `Papers.arxiv_2305_00232.auxElem_tendsto_u_dag`,
  `Papers.arxiv_2305_00232.auxElem_mem_DF_eventually`,
  `Papers.arxiv_2305_00232.auxel_1_noSmoothness`,
  `Papers.arxiv_2305_00232.auxel_1_holder`,
  `Papers.arxiv_2305_00232.auxel_1_lowOrder`.
* `Papers.arxiv_2305_00232.auxElem_mem_D_eventually_of_tendsto`,
  `Papers.arxiv_2305_00232.auxElem_mem_D_eventually`,
  `Papers.arxiv_2305_00232.auxElem_mem_D_eventually_rpow`,
  `Papers.arxiv_2305_00232.auxElem_mem_D_eventually_kappa`,
  `Papers.arxiv_2305_00232.auxElem_mem_D_eventually_lowOrder`,
  `Papers.arxiv_2305_00232.auxel_2_noSmoothness`,
  `Papers.arxiv_2305_00232.auxel_2_holder`,
  `Papers.arxiv_2305_00232.auxel_2_lowOrder`.

## Source correspondence

Formalizes material from `HKP_arxiv.tex` (`arXiv:2305.00232v1`):
* Section 7.1 (Example, `\eqref{eq:rbeta}`--`\eqref{eq:uaux-def}`), Lemma `\ref{th:auxel_0}`.
* Section 7.2, Lemmas `\ref{th:low-order-rate}` and `\ref{th:low-order-rate-b}`.
* Section 7.4, Lemmas `\ref{th:auxel_1}` and `\ref{th:auxel_2}`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Asymptotics Filter Set Topology

namespace Papers.arxiv_2305_00232

/-! ### 1. Regularization Family Bridges and Cited Operator Bounds -/

section Bridges

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [TopologicalSpace.SeparableSpace Z]
  {eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z}

/-- Existence of an explicit linear regularization family for `A.G` with saturation
`1 + A.a ≤ p₀`, realized by iterated Lavrentiev regularization of order
`m = ⌊1 + A.a⌋₊ + 1 ≥ 1` (`arXiv:2305.00232v1`, Section 7.1, Example). -/
theorem exists_posTypeRegFamily_ge
    (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ) :
    ∃ (p₀ cStar cS : ℝ) (_ : A.G.PosTypeRegFamily p₀ cStar cS), 1 + A.a ≤ p₀ := by
  let m : ℕ := Nat.floor (1 + A.a) + 1
  have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hp₀ : 1 + A.a ≤ (m : ℝ) := by
    dsimp [m]
    push_cast
    exact (Nat.lt_floor_add_one (1 + A.a)).le
  exact ⟨(m : ℝ), _, _, A.G.iteratedLavrentievFamily A.isPositiveType_G hm, hp₀⟩

/-- Lemma `\ref{th:auxel_0}` (`arXiv:2305.00232v1`, Section 7.1): for any linear regularization
family `(R_β)_{β > 0}`, there exists `c > 0` such that `‖R_β G^p‖ ≤ c * β ^ (p - 1)` for all
`0 < p ≤ 1` and `β > 0`. -/
theorem auxel_0_bound {G : X →L[ℝ] X} {κ p₀ cStar cS : ℝ} (hG : G.IsPositiveType κ)
    (R : G.PosTypeRegFamily p₀ cStar cS) :
    ∃ c > 0, ∀ ⦃p β : ℝ⦄, 0 < p → p ≤ 1 → 0 < β →
      ‖(R.regOp β).comp (G.posTypePow p)‖ ≤ c * β ^ (p - 1) := by
  refine ⟨2 * (κ + 1) * max (cS + 1) cStar, ?_, fun p β hp0 hp1 hβ ↦
    R.norm_regOp_comp_posTypePow_le hG hp0 hp1 hβ⟩
  have hκ : 0 < κ := hG.pos
  have hcS : 0 < cS := R.cS_pos
  have hcStar : 0 < cStar := R.cStar_pos
  positivity

/-- Lemma `\ref{th:low-order-rate}` (`arXiv:2305.00232v1`, Section 7.2): for every
`u ∈ D(log G)` and `0 ≤ p < p₀`, `‖S_β G^p u‖ = O(β^p * φ(β))` as `β → 0⁺`. -/
theorem low_order_rate_residual {G : X →L[ℝ] X} {κ p₀ cStar cS : ℝ} (hG : G.IsPositiveType κ)
    (R : G.PosTypeRegFamily p₀ cStar cS) {p : ℝ} (hp0 : 0 ≤ p) (hp_lt : p < p₀) {u : X}
    (hu : u ∈ G.posTypeLogDomain) :
    (fun β : ℝ ↦ ‖R.residual β (G.posTypePow p u)‖) =O[𝓝[>] 0]
      fun β : ℝ ↦ β ^ p * lowOrderPhi β := by
  simpa only [lowOrderPhi_def, div_eq_mul_inv] using
    R.isBigO_residual_comp_posTypePow_of_mem_logDomain hG hp0 hp_lt hu

/-- Lemma `\ref{th:low-order-rate-b}` (`arXiv:2305.00232v1`, Section 7.2): for every
`u ∈ D(log G)`, `‖R_β u‖ = O((β * log (1 / β))⁻¹)` as `β → 0⁺`. -/
theorem low_order_rate_regOp {G : X →L[ℝ] X} {κ p₀ cStar cS : ℝ} (hG : G.IsPositiveType κ)
    (R : G.PosTypeRegFamily p₀ cStar cS) {u : X} (hu : u ∈ G.posTypeLogDomain) :
    (fun β : ℝ ↦ ‖R.regOp β u‖) =O[𝓝[>] 0] fun β : ℝ ↦ (β * Real.log (1 / β))⁻¹ :=
  R.isBigO_regOp_of_mem_logDomain hG hu

end Bridges

/-! ### 2. Auxiliary Elements `\eqref{eq:uaux-def}` and Scale Functions `g₁, g₂, g₃` -/

section AuxDef

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Auxiliary element `u_{aux,β} = ubar + R_β (G (u† - ubar))` from `\eqref{eq:uaux-def}` of
`arXiv:2305.00232v1`. -/
def auxElem (G : X →L[ℝ] X) {p₀ cStar cS : ℝ} (R : G.PosTypeRegFamily p₀ cStar cS)
    (ubar u_dag : X) (β : ℝ) : X :=
  ubar + R.regOp β (G (u_dag - ubar))

/-- Definitional unfolding of `auxElem`. -/
theorem auxElem_def (G : X →L[ℝ] X) {p₀ cStar cS : ℝ} (R : G.PosTypeRegFamily p₀ cStar cS)
    (ubar u_dag : X) (β : ℝ) :
    auxElem G R ubar u_dag β = ubar + R.regOp β (G (u_dag - ubar)) := by
  rw [auxElem]

/-- Exact difference `u_{aux,β} - ubar = R_β (G (u† - ubar))`. -/
@[simp, grind =]
theorem auxElem_sub_ubar (G : X →L[ℝ] X) {p₀ cStar cS : ℝ}
    (R : G.PosTypeRegFamily p₀ cStar cS) (ubar u_dag : X) (β : ℝ) :
    auxElem G R ubar u_dag β - ubar = R.regOp β (G (u_dag - ubar)) := by
  rw [auxElem_def, add_sub_cancel_left]

/-- Companion residual representation `u_{aux,β} = u† - S_β (u† - ubar)` from
`\eqref{eq:uaux-def}`. -/
theorem auxElem_eq_u_dag_sub_residual (G : X →L[ℝ] X) {p₀ cStar cS : ℝ}
    (R : G.PosTypeRegFamily p₀ cStar cS) (ubar u_dag : X) (β : ℝ) :
    auxElem G R ubar u_dag β = u_dag - R.residual β (u_dag - ubar) := by
  rw [auxElem_def, R.residual_apply]
  abel

/-- Difference with the exact solution: `u_{aux,β} - u† = -S_β (u† - ubar)`. -/
theorem auxElem_sub_u_dag (G : X →L[ℝ] X) {p₀ cStar cS : ℝ}
    (R : G.PosTypeRegFamily p₀ cStar cS) (ubar u_dag : X) (β : ℝ) :
    auxElem G R ubar u_dag β - u_dag = -R.residual β (u_dag - ubar) := by
  rw [auxElem_eq_u_dag_sub_residual, sub_sub_cancel_left]

/-- For `β > 0`, `u_{aux,β} - ubar` lies in `range G = X₁`. -/
theorem auxElem_sub_ubar_mem_range (G : X →L[ℝ] X) {p₀ cStar cS : ℝ}
    (R : G.PosTypeRegFamily p₀ cStar cS) (ubar u_dag : X) {β : ℝ} (hβ : 0 < β) :
    auxElem G R ubar u_dag β - ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X) := by
  rw [auxElem_sub_ubar]
  have hcomm : R.regOp β (G (u_dag - ubar)) = G (R.regOp β (u_dag - ubar)) :=
    DFunLike.congr_fun (R.comm_self hβ) (u_dag - ubar)
  rw [hcomm]
  exact ⟨R.regOp β (u_dag - ubar), rfl⟩

/-- If `ubar ∈ range G`, then `u_{aux,β} ∈ range G` for every `β > 0`. -/
theorem auxElem_mem_range {G : X →L[ℝ] X} {p₀ cStar cS : ℝ}
    (R : G.PosTypeRegFamily p₀ cStar cS) {ubar : X}
    (hubar : ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X)) (u_dag : X) {β : ℝ} (hβ : 0 < β) :
    auxElem G R ubar u_dag β ∈ LinearMap.range (G : X →ₗ[ℝ] X) := by
  have heq : auxElem G R ubar u_dag β = ubar + (auxElem G R ubar u_dag β - ubar) := by abel
  rw [heq]
  exact Submodule.add_mem _ hubar (auxElem_sub_ubar_mem_range G R ubar u_dag hβ)

/-- Coefficient function `g₁(β) = ‖u_{aux,β} - u†‖` from `\eqref{eq:auxel-a}`. -/
def auxG1 (G : X →L[ℝ] X) {p₀ cStar cS : ℝ} (R : G.PosTypeRegFamily p₀ cStar cS)
    (ubar u_dag : X) (β : ℝ) : ℝ :=
  ‖auxElem G R ubar u_dag β - u_dag‖

/-- Definitional unfolding of `auxG1`. -/
theorem auxG1_def (G : X →L[ℝ] X) {p₀ cStar cS : ℝ} (R : G.PosTypeRegFamily p₀ cStar cS)
    (ubar u_dag : X) (β : ℝ) :
    auxG1 G R ubar u_dag β = ‖auxElem G R ubar u_dag β - u_dag‖ := by
  rw [auxG1]

/-- Nonnegativity of `auxG1`. -/
theorem auxG1_nonneg (G : X →L[ℝ] X) {p₀ cStar cS : ℝ} (R : G.PosTypeRegFamily p₀ cStar cS)
    (ubar u_dag : X) (β : ℝ) :
    0 ≤ auxG1 G R ubar u_dag β := by
  rw [auxG1_def]
  exact norm_nonneg _

/-- Identity `‖u_{aux,β} - u†‖ = g₁(β)` (`\eqref{eq:auxel-a}`). -/
theorem norm_auxElem_sub_u_dag (G : X →L[ℝ] X) {p₀ cStar cS : ℝ}
    (R : G.PosTypeRegFamily p₀ cStar cS) (ubar u_dag : X) (β : ℝ) :
    ‖auxElem G R ubar u_dag β - u_dag‖ = auxG1 G R ubar u_dag β :=
  (auxG1_def G R ubar u_dag β).symm

/-- Residual norm representation `g₁(β) = ‖S_β (u† - ubar)‖`. -/
theorem auxG1_eq (G : X →L[ℝ] X) {p₀ cStar cS : ℝ} (R : G.PosTypeRegFamily p₀ cStar cS)
    (ubar u_dag : X) (β : ℝ) :
    auxG1 G R ubar u_dag β = ‖R.residual β (u_dag - ubar)‖ := by
  rw [auxG1_def, auxElem_sub_u_dag, norm_neg]

/-- Coefficient function `g₂(β) = β ^ (-a) * ‖u_{aux,β} - u†‖_{-a}` from
`\eqref{eq:auxel-b}`. -/
def auxG2 (G : X →L[ℝ] X) {p₀ cStar cS : ℝ} (R : G.PosTypeRegFamily p₀ cStar cS)
    (a : ℝ) (ubar u_dag : X) (β : ℝ) : ℝ :=
  β ^ (-a) * G.posTypeScaleNorm (-a) (auxElem G R ubar u_dag β - u_dag)

/-- Definitional unfolding of `auxG2`. -/
theorem auxG2_def (G : X →L[ℝ] X) {p₀ cStar cS : ℝ} (R : G.PosTypeRegFamily p₀ cStar cS)
    (a : ℝ) (ubar u_dag : X) (β : ℝ) :
    auxG2 G R a ubar u_dag β =
      β ^ (-a) * G.posTypeScaleNorm (-a) (auxElem G R ubar u_dag β - u_dag) := by
  rw [auxG2]

/-- Nonnegativity of `auxG2` for `β ≥ 0`. -/
theorem auxG2_nonneg (G : X →L[ℝ] X) {p₀ cStar cS : ℝ} (R : G.PosTypeRegFamily p₀ cStar cS)
    (a : ℝ) (ubar u_dag : X) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ auxG2 G R a ubar u_dag β := by
  rw [auxG2_def]
  exact mul_nonneg (Real.rpow_nonneg hβ (-a)) (G.posTypeScaleNorm_nonneg (-a) _)

/-- Scale-norm identity `‖u_{aux,β} - u†‖_{-a} = g₂(β) * β ^ a` for `β > 0`
(`\eqref{eq:auxel-b}`). -/
theorem scaleNorm_neg_auxElem_sub_u_dag (G : X →L[ℝ] X) {p₀ cStar cS : ℝ}
    (R : G.PosTypeRegFamily p₀ cStar cS) (a : ℝ) (ubar u_dag : X) {β : ℝ} (hβ : 0 < β) :
    G.posTypeScaleNorm (-a) (auxElem G R ubar u_dag β - u_dag) =
      auxG2 G R a ubar u_dag β * β ^ a := by
  rw [auxG2_def, mul_comm (β ^ (-a)), mul_assoc, ← Real.rpow_add hβ, neg_add_cancel,
    Real.rpow_zero, mul_one]

/-- Representation `g₂(β) = β ^ (-a) * ‖G^a S_β (u† - ubar)‖` for `a ≥ 0`. -/
theorem auxG2_eq (G : X →L[ℝ] X) {p₀ cStar cS : ℝ} (R : G.PosTypeRegFamily p₀ cStar cS)
    {a : ℝ} (ha : 0 ≤ a) (ubar u_dag : X) (β : ℝ) :
    auxG2 G R a ubar u_dag β = β ^ (-a) * ‖G.posTypePow a (R.residual β (u_dag - ubar))‖ := by
  rw [auxG2_def, auxElem_sub_u_dag, G.posTypeScaleNorm_neg ha, map_neg, norm_neg]

/-- Commuted representation `g₂(β) = β ^ (-a) * ‖(S_β ∘ G^a) (u† - ubar)‖` for `a ≥ 0` and
`β > 0`. -/
theorem auxG2_eq_comp [CompleteSpace X] {G : X →L[ℝ] X} {κ p₀ cStar cS : ℝ}
    (hG : G.IsPositiveType κ) (R : G.PosTypeRegFamily p₀ cStar cS) {a : ℝ} (ha : 0 ≤ a)
    (ubar u_dag : X) {β : ℝ} (hβ : 0 < β) :
    auxG2 G R a ubar u_dag β =
      β ^ (-a) * ‖((R.residual β).comp (G.posTypePow a)) (u_dag - ubar)‖ := by
  rw [auxG2_eq G R ha ubar u_dag β]
  congr 2
  exact DFunLike.congr_fun (R.residual_comm_posTypePow hG hβ a).symm (u_dag - ubar)

/-- Coefficient function `g₃(β) = β * ‖u_{aux,β} - ubar‖₁` from `\eqref{eq:auxel-c}`. -/
def auxG3 (G : X →L[ℝ] X) {p₀ cStar cS : ℝ} (R : G.PosTypeRegFamily p₀ cStar cS)
    (ubar u_dag : X) (β : ℝ) : ℝ :=
  β * G.posTypeScaleNorm 1 (auxElem G R ubar u_dag β - ubar)

/-- Definitional unfolding of `auxG3`. -/
theorem auxG3_def (G : X →L[ℝ] X) {p₀ cStar cS : ℝ} (R : G.PosTypeRegFamily p₀ cStar cS)
    (ubar u_dag : X) (β : ℝ) :
    auxG3 G R ubar u_dag β = β * G.posTypeScaleNorm 1 (auxElem G R ubar u_dag β - ubar) := by
  rw [auxG3]

/-- Nonnegativity of `auxG3` for `β ≥ 0`. -/
theorem auxG3_nonneg (G : X →L[ℝ] X) {p₀ cStar cS : ℝ} (R : G.PosTypeRegFamily p₀ cStar cS)
    (ubar u_dag : X) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ auxG3 G R ubar u_dag β := by
  rw [auxG3_def]
  exact mul_nonneg hβ (G.posTypeScaleNorm_nonneg 1 _)

/-- Scale-norm identity `‖u_{aux,β} - ubar‖₁ = g₃(β) * β⁻¹` for `β > 0`
(`\eqref{eq:auxel-c}`). -/
theorem scaleNorm_one_auxElem_sub_ubar (G : X →L[ℝ] X) {p₀ cStar cS : ℝ}
    (R : G.PosTypeRegFamily p₀ cStar cS) (ubar u_dag : X) {β : ℝ} (hβ : 0 < β) :
    G.posTypeScaleNorm 1 (auxElem G R ubar u_dag β - ubar) =
      auxG3 G R ubar u_dag β * β⁻¹ := by
  rw [auxG3_def, mul_comm β, mul_assoc, mul_inv_cancel₀ hβ.ne', mul_one]

/-- Representation `g₃(β) = β * ‖R_β (u† - ubar)‖` for injective `G` and `β > 0`. -/
theorem auxG3_eq {G : X →L[ℝ] X} (hinj : Function.Injective G) {p₀ cStar cS : ℝ}
    (R : G.PosTypeRegFamily p₀ cStar cS) (ubar u_dag : X) {β : ℝ} (hβ : 0 < β) :
    auxG3 G R ubar u_dag β = β * ‖R.regOp β (u_dag - ubar)‖ := by
  rw [auxG3_def, auxElem_sub_ubar]
  have hcomm : R.regOp β (G (u_dag - ubar)) = G (R.regOp β (u_dag - ubar)) :=
    DFunLike.congr_fun (R.comm_self hβ) (u_dag - ubar)
  rw [hcomm, G.posTypeScaleNorm_one_apply hinj]

private lemma mem_closure_range_sub {G : X →L[ℝ] X} {u v : X}
    (hu : u ∈ closure (G.range : Set X)) (hv : v ∈ LinearMap.range (G : X →ₗ[ℝ] X)) :
    u - v ∈ closure (G.range : Set X) := by
  have hv_cl : v ∈ closure (G.range : Set X) := subset_closure hv
  rw [← Submodule.topologicalClosure_coe (G.range : Submodule ℝ X)] at hu hv_cl ⊢
  exact G.range.topologicalClosure.sub_mem hu hv_cl

private lemma tendsto_zero_of_mem_closure_range_of_uniform_bound {G : X →L[ℝ] X}
    {T : ℝ → (X →L[ℝ] X)} {C : ℝ} (hC : 0 < C) (hT_bd : ∀ ⦃β : ℝ⦄, 0 < β → ‖T β‖ ≤ C)
    (hT_range : ∀ y : X, Tendsto (fun β : ℝ ↦ T β (G y)) (𝓝[>] 0) (𝓝 0))
    {v : X} (hv : v ∈ closure (G.range : Set X)) :
    Tendsto (fun β : ℝ ↦ T β v) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨z, hz_mem, hvz⟩ := Metric.mem_closure_iff.mp hv (ε / (2 * C)) (by positivity)
  obtain ⟨y, rfl⟩ := hz_mem
  have hev : ∀ᶠ β in 𝓝[>] (0 : ℝ), ‖T β (G y)‖ < ε / 2 := by
    have hball : ∀ᶠ β in 𝓝[>] (0 : ℝ), T β (G y) ∈ Metric.ball (0 : X) (ε / 2) :=
      (hT_range y).eventually (Metric.ball_mem_nhds 0 (half_pos hε))
    exact hball.mono fun _ h ↦ mem_ball_zero_iff.mp h
  filter_upwards [self_mem_nhdsWithin, hev] with β (hβ : 0 < β) hβ_lt
  rw [dist_zero_right]
  rw [dist_eq_norm] at hvz
  have hdiff : ‖T β (v - G y)‖ ≤ ε / 2 := by
    calc ‖T β (v - G y)‖
        ≤ ‖T β‖ * ‖v - G y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * (ε / (2 * C)) := mul_le_mul (hT_bd hβ) hvz.le (norm_nonneg _) hC.le
      _ = ε / 2 := by field_simp
  calc ‖T β v‖
      = ‖T β (v - G y) + T β (G y)‖ := by rw [← map_add, sub_add_cancel]
    _ ≤ ‖T β (v - G y)‖ + ‖T β (G y)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hdiff hβ_lt
    _ = ε := add_halves ε

end AuxDef

/-! ### 3. Lemma `\ref{th:auxel_1}`: Boundedness and Decay of `g₁, g₂, g₃` -/

section AuxEl1

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [TopologicalSpace.SeparableSpace Z]
  {eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z}

/-- Boundedness part of Lemma `\ref{th:auxel_1}`: for `1 + A.a ≤ p₀`, the three functions
`g₁, g₂, g₃` are uniformly bounded on `(0, ∞)`. -/
theorem auxG_bounded (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ) {p₀ cStar cS : ℝ}
    (R : A.G.PosTypeRegFamily p₀ cStar cS) (hp₀ : 1 + A.a ≤ p₀) :
    ∃ C > 0, ∀ ⦃β : ℝ⦄, 0 < β →
      auxG1 A.G R A.ubar A.u_dag β ≤ C ∧
        auxG2 A.G R A.a A.ubar A.u_dag β ≤ C ∧
        auxG3 A.G R A.ubar A.u_dag β ≤ C := by
  let C : ℝ := max cS cStar * ‖A.u_dag - A.ubar‖ + 1
  have hC : 0 < C := by
    have : 0 ≤ max cS cStar * ‖A.u_dag - A.ubar‖ :=
      mul_nonneg (le_trans R.cS_pos.le (le_max_left _ _)) (norm_nonneg _)
    linarith
  refine ⟨C, hC, fun β hβ ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [auxG1_eq]
    calc ‖R.residual β (A.u_dag - A.ubar)‖
        ≤ ‖R.residual β‖ * ‖A.u_dag - A.ubar‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ cS * ‖A.u_dag - A.ubar‖ := mul_le_mul_of_nonneg_right (R.norm_residual_le hβ)
          (norm_nonneg _)
      _ ≤ max cS cStar * ‖A.u_dag - A.ubar‖ := mul_le_mul_of_nonneg_right (le_max_left _ _)
          (norm_nonneg _)
      _ ≤ C := le_add_of_nonneg_right zero_le_one
  · have ha_mem : A.a ∈ Icc 0 p₀ := ⟨A.a_pos.le, by linarith⟩
    have hbd_pow : ‖(R.residual β).comp (A.G.posTypePow A.a)‖ ≤ cS * β ^ A.a := by
      simpa only [← R.residual_def] using R.norm_residual_comp_pow_le hβ ha_mem
    rw [auxG2_eq_comp A.isPositiveType_G R A.a_pos.le A.ubar A.u_dag hβ]
    calc β ^ (-A.a) * ‖((R.residual β).comp (A.G.posTypePow A.a)) (A.u_dag - A.ubar)‖
        ≤ β ^ (-A.a) * (‖(R.residual β).comp (A.G.posTypePow A.a)‖ * ‖A.u_dag - A.ubar‖) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ β ^ (-A.a) * (cS * β ^ A.a * ‖A.u_dag - A.ubar‖) := by gcongr
      _ = (β ^ (-A.a) * β ^ A.a) * cS * ‖A.u_dag - A.ubar‖ := by ring
      _ = cS * ‖A.u_dag - A.ubar‖ := by
          rw [← Real.rpow_add hβ, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ max cS cStar * ‖A.u_dag - A.ubar‖ := mul_le_mul_of_nonneg_right (le_max_left _ _)
          (norm_nonneg _)
      _ ≤ C := le_add_of_nonneg_right zero_le_one
  · rw [auxG3_eq A.injective_G R A.ubar A.u_dag hβ]
    calc β * ‖R.regOp β (A.u_dag - A.ubar)‖
        ≤ β * (‖R.regOp β‖ * ‖A.u_dag - A.ubar‖) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ β * ((cStar / β) * ‖A.u_dag - A.ubar‖) := by
          gcongr
          exact R.norm_regOp_le hβ
      _ = cStar * ‖A.u_dag - A.ubar‖ := by
          field_simp [hβ.ne']
      _ ≤ max cS cStar * ‖A.u_dag - A.ubar‖ := mul_le_mul_of_nonneg_right (le_max_right _ _)
          (norm_nonneg _)
      _ ≤ C := le_add_of_nonneg_right zero_le_one

/-- Convergence `g₁(β) → 0` as `β → 0⁺` when `u† ∈ closure (range G)`. -/
theorem auxG1_tendsto_zero (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ) {p₀ cStar cS : ℝ}
    (R : A.G.PosTypeRegFamily p₀ cStar cS) (hu_dag : A.u_dag ∈ closure (A.G.range : Set X)) :
    Tendsto (fun β : ℝ ↦ auxG1 A.G R A.ubar A.u_dag β) (𝓝[>] 0) (𝓝 0) := by
  have hsub : A.u_dag - A.ubar ∈ closure (A.G.range : Set X) :=
    mem_closure_range_sub hu_dag A.ubar_mem_range
  have hT := R.tendsto_residual_zero_of_mem_closure_range A.isPositiveType_G hsub
  simpa only [auxG1_eq, norm_zero] using hT.norm

/-- Convergence `g₂(β) → 0` as `β → 0⁺` when `u† ∈ closure (range G)` and `1 + A.a ≤ p₀`. -/
theorem auxG2_tendsto_zero (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ) {p₀ cStar cS : ℝ}
    (R : A.G.PosTypeRegFamily p₀ cStar cS) (hp₀ : 1 + A.a ≤ p₀)
    (hu_dag : A.u_dag ∈ closure (A.G.range : Set X)) :
    Tendsto (fun β : ℝ ↦ auxG2 A.G R A.a A.ubar A.u_dag β) (𝓝[>] 0) (𝓝 0) := by
  have hsub : A.u_dag - A.ubar ∈ closure (A.G.range : Set X) :=
    mem_closure_range_sub hu_dag A.ubar_mem_range
  let T : ℝ → (X →L[ℝ] X) := fun β ↦ β ^ (-A.a) • (R.residual β).comp (A.G.posTypePow A.a)
  have hT_bd : ∀ ⦃β : ℝ⦄, 0 < β → ‖T β‖ ≤ cS := by
    intro β hβ
    have ha_mem : A.a ∈ Icc 0 p₀ := ⟨A.a_pos.le, by linarith⟩
    have hbd_pow : ‖(R.residual β).comp (A.G.posTypePow A.a)‖ ≤ cS * β ^ A.a := by
      simpa only [← R.residual_def] using R.norm_residual_comp_pow_le hβ ha_mem
    rw [show T β = β ^ (-A.a) • (R.residual β).comp (A.G.posTypePow A.a) from rfl,
      norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hβ.le _)]
    calc β ^ (-A.a) * ‖(R.residual β).comp (A.G.posTypePow A.a)‖
        ≤ β ^ (-A.a) * (cS * β ^ A.a) := by gcongr
      _ = (β ^ (-A.a) * β ^ A.a) * cS := by ring
      _ = cS := by rw [← Real.rpow_add hβ, neg_add_cancel, Real.rpow_zero, one_mul]
  have hT_range : ∀ y : X, Tendsto (fun β : ℝ ↦ T β (A.G y)) (𝓝[>] 0) (𝓝 0) := by
    intro y
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun β : ℝ ↦ cS * ‖y‖ * β) (𝓝[>] 0) (𝓝 0) := by
      simpa using
        ((continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := (0 : ℝ))).const_mul (cS * ‖y‖)).tendsto
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    have ha1_mem : A.a + 1 ∈ Icc 0 p₀ := ⟨by linarith [A.a_pos], by linarith⟩
    have hbd_pow : ‖(R.residual β).comp (A.G.posTypePow (A.a + 1))‖ ≤ cS * β ^ (A.a + 1) := by
      simpa only [← R.residual_def] using R.norm_residual_comp_pow_le hβ ha1_mem
    have h1 : A.G y = A.G.posTypePow 1 y := by rw [A.G.posTypePow_one]
    have hGy : A.G.posTypePow A.a (A.G y) = A.G.posTypePow (A.a + 1) y := by
      rw [h1, ← ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.posTypePow_comp_posTypePow A.isPositiveType_G A.a_pos.le zero_le_one]
    rw [show T β (A.G y) = β ^ (-A.a) • R.residual β (A.G.posTypePow A.a (A.G y)) from rfl,
      hGy, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hβ.le _)]
    calc β ^ (-A.a) * ‖((R.residual β).comp (A.G.posTypePow (A.a + 1))) y‖
        ≤ β ^ (-A.a) * (‖(R.residual β).comp (A.G.posTypePow (A.a + 1))‖ * ‖y‖) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ β ^ (-A.a) * (cS * β ^ (A.a + 1) * ‖y‖) := by gcongr
      _ = cS * ‖y‖ * (β ^ (-A.a) * β ^ (A.a + 1)) := by ring
      _ = cS * ‖y‖ * β := by
          rw [← Real.rpow_add hβ, neg_add_cancel_left, Real.rpow_one]
  have hlim : Tendsto (fun β : ℝ ↦ ‖T β (A.u_dag - A.ubar)‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_zero_of_mem_closure_range_of_uniform_bound R.cS_pos hT_bd hT_range
      hsub).norm
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
  rw [auxG2_eq_comp A.isPositiveType_G R A.a_pos.le A.ubar A.u_dag hβ]
  simp [T, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hβ.le _)]

/-- Convergence `g₃(β) → 0` as `β → 0⁺` when `u† ∈ closure (range G)`. -/
theorem auxG3_tendsto_zero (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ) {p₀ cStar cS : ℝ}
    (R : A.G.PosTypeRegFamily p₀ cStar cS) (hu_dag : A.u_dag ∈ closure (A.G.range : Set X)) :
    Tendsto (fun β : ℝ ↦ auxG3 A.G R A.ubar A.u_dag β) (𝓝[>] 0) (𝓝 0) := by
  have hsub : A.u_dag - A.ubar ∈ closure (A.G.range : Set X) :=
    mem_closure_range_sub hu_dag A.ubar_mem_range
  let T : ℝ → (X →L[ℝ] X) := fun β ↦ β • R.regOp β
  have hT_bd : ∀ ⦃β : ℝ⦄, 0 < β → ‖T β‖ ≤ cStar := by
    intro β hβ
    rw [show T β = β • R.regOp β from rfl, norm_smul, Real.norm_of_nonneg hβ.le]
    calc β * ‖R.regOp β‖
        ≤ β * (cStar / β) := by gcongr; exact R.norm_regOp_le hβ
      _ = cStar := mul_div_cancel₀ cStar hβ.ne'
  have hT_range : ∀ y : X, Tendsto (fun β : ℝ ↦ T β (A.G y)) (𝓝[>] 0) (𝓝 0) := by
    intro y
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun β : ℝ ↦ (cS + 1) * ‖y‖ * β) (𝓝[>] 0) (𝓝 0) := by
      simpa using
        ((continuousWithinAt_id (s := Ioi (0 : ℝ))
          (x := (0 : ℝ))).const_mul ((cS + 1) * ‖y‖)).tendsto
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    rw [show T β (A.G y) = β • ((R.regOp β).comp A.G) y from rfl, norm_smul,
      Real.norm_of_nonneg hβ.le]
    calc β * ‖((R.regOp β).comp A.G) y‖
        ≤ β * (‖(R.regOp β).comp A.G‖ * ‖y‖) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ β * ((cS + 1) * ‖y‖) := by
          gcongr
          exact R.norm_regOp_comp_self_le hβ
      _ = (cS + 1) * ‖y‖ * β := by ring
  have hlim : Tendsto (fun β : ℝ ↦ ‖T β (A.u_dag - A.ubar)‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_zero_of_mem_closure_range_of_uniform_bound R.cStar_pos hT_bd hT_range
      hsub).norm
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
  rw [auxG3_eq A.injective_G R A.ubar A.u_dag hβ]
  simp [T, norm_smul, Real.norm_of_nonneg hβ.le]

/-- Strong convergence `u_{aux,β} → u†` as `β → 0⁺` whenever `u† ∈ closure (range G)`. -/
theorem auxElem_tendsto_u_dag (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {p₀ cStar cS : ℝ} (R : A.G.PosTypeRegFamily p₀ cStar cS)
    (hu_dag : A.u_dag ∈ closure (A.G.range : Set X)) :
    Tendsto (fun β : ℝ ↦ auxElem A.G R A.ubar A.u_dag β) (𝓝[>] 0) (𝓝 A.u_dag) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [auxG1_def] using auxG1_tendsto_zero A R hu_dag

/-- Eventual membership `u_{aux,β} ∈ DF` as `β → 0⁺` whenever `u† ∈ closure (range G)`. -/
theorem auxElem_mem_DF_eventually (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {p₀ cStar cS : ℝ} (R : A.G.PosTypeRegFamily p₀ cStar cS)
    (hu_dag : A.u_dag ∈ closure (A.G.range : Set X)) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ), auxElem A.G R A.ubar A.u_dag β ∈ A.DF :=
  (auxElem_tendsto_u_dag A R hu_dag).eventually
    (mem_interior_iff_mem_nhds.mp A.u_dag_mem_interior)

/-- Lemma `\ref{th:auxel_1}`, item 1 (no explicit smoothness): if `u† ∈ closure (range G)` and
`1 + A.a ≤ p₀`, then `g₁(β), g₂(β), g₃(β) → 0` as `β → 0⁺`. -/
theorem auxel_1_noSmoothness (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {p₀ cStar cS : ℝ} (R : A.G.PosTypeRegFamily p₀ cStar cS) (hp₀ : 1 + A.a ≤ p₀)
    (hu_dag : A.u_dag ∈ closure (A.G.range : Set X)) :
    Tendsto (fun β : ℝ ↦ auxG1 A.G R A.ubar A.u_dag β) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun β : ℝ ↦ auxG2 A.G R A.a A.ubar A.u_dag β) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun β : ℝ ↦ auxG3 A.G R A.ubar A.u_dag β) (𝓝[>] 0) (𝓝 0) :=
  ⟨auxG1_tendsto_zero A R hu_dag, auxG2_tendsto_zero A R hp₀ hu_dag,
    auxG3_tendsto_zero A R hu_dag⟩

/-- Lemma `\ref{th:auxel_1}`, item 2 (Hölder smoothness): if `0 < p ≤ 1`,
`u† ∈ A.G.posTypeScaleSubmodule p`, and `1 + A.a ≤ p₀`, then `g₁, g₂, g₃` are `O(β^p)` as
`β → 0⁺`. -/
theorem auxel_1_holder (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {p₀ cStar cS : ℝ} (R : A.G.PosTypeRegFamily p₀ cStar cS) (hp₀ : 1 + A.a ≤ p₀)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hu_dag : A.u_dag ∈ A.G.posTypeScaleSubmodule p) :
    (fun β : ℝ ↦ auxG1 A.G R A.ubar A.u_dag β) =O[𝓝[>] 0] (fun β ↦ β ^ p) ∧
      (fun β : ℝ ↦ auxG2 A.G R A.a A.ubar A.u_dag β) =O[𝓝[>] 0] (fun β ↦ β ^ p) ∧
      (fun β : ℝ ↦ auxG3 A.G R A.ubar A.u_dag β) =O[𝓝[>] 0] (fun β ↦ β ^ p) := by
  have hubar_p : A.ubar ∈ A.G.posTypeScaleSubmodule p :=
    A.G.posTypeScaleSubmodule_antitone A.isPositiveType_G hp1 A.ubar_mem_scaleOne
  have hsub_p : A.u_dag - A.ubar ∈ A.G.posTypeScaleSubmodule p :=
    Submodule.sub_mem _ hu_dag hubar_p
  obtain ⟨w, hw⟩ := (A.G.mem_posTypeScaleSubmodule_of_pos hp0).mp hsub_p
  have hp_mem : p ∈ Icc 0 p₀ := ⟨hp0.le, by linarith [A.a_pos]⟩
  have hap_mem : A.a + p ∈ Icc 0 p₀ := ⟨by linarith [A.a_pos], by linarith⟩
  refine ⟨IsBigO.of_bound (cS * ‖w‖) ?_, IsBigO.of_bound (cS * ‖w‖) ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    have hbd_pow : ‖(R.residual β).comp (A.G.posTypePow p)‖ ≤ cS * β ^ p := by
      simpa only [← R.residual_def] using R.norm_residual_comp_pow_le hβ hp_mem
    rw [Real.norm_of_nonneg (auxG1_nonneg _ _ _ _ _),
      Real.norm_of_nonneg (Real.rpow_nonneg hβ.le _), auxG1_eq, ← hw]
    calc ‖R.residual β (A.G.posTypePow p w)‖
        = ‖((R.residual β).comp (A.G.posTypePow p)) w‖ := rfl
      _ ≤ ‖(R.residual β).comp (A.G.posTypePow p)‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (cS * β ^ p) * ‖w‖ := mul_le_mul_of_nonneg_right hbd_pow (norm_nonneg _)
      _ = cS * ‖w‖ * β ^ p := by ring
  · filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    have hbd_pow : ‖(R.residual β).comp (A.G.posTypePow (A.a + p))‖ ≤ cS * β ^ (A.a + p) := by
      simpa only [← R.residual_def] using R.norm_residual_comp_pow_le hβ hap_mem
    have hpow : (A.G.posTypePow A.a) (A.G.posTypePow p w) = A.G.posTypePow (A.a + p) w :=
      DFunLike.congr_fun
        (A.G.posTypePow_comp_posTypePow A.isPositiveType_G A.a_pos.le hp0.le) w
    rw [Real.norm_of_nonneg (auxG2_nonneg _ _ _ _ _ hβ.le),
      Real.norm_of_nonneg (Real.rpow_nonneg hβ.le _),
      auxG2_eq_comp A.isPositiveType_G R A.a_pos.le A.ubar A.u_dag hβ, ← hw,
      ContinuousLinearMap.comp_apply, hpow]
    calc β ^ (-A.a) * ‖((R.residual β).comp (A.G.posTypePow (A.a + p))) w‖
        ≤ β ^ (-A.a) * (‖(R.residual β).comp (A.G.posTypePow (A.a + p))‖ * ‖w‖) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ β ^ (-A.a) * ((cS * β ^ (A.a + p)) * ‖w‖) := by gcongr
      _ = (cS * ‖w‖) * (β ^ (-A.a) * β ^ (A.a + p)) := by ring
      _ = cS * ‖w‖ * β ^ p := by
          rw [← Real.rpow_add hβ, neg_add_cancel_left]
  · obtain ⟨c, hc, hbd⟩ := auxel_0_bound A.isPositiveType_G R
    refine IsBigO.of_bound (c * ‖w‖) ?_
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    rw [Real.norm_of_nonneg (auxG3_nonneg _ _ _ _ hβ.le),
      Real.norm_of_nonneg (Real.rpow_nonneg hβ.le _),
      auxG3_eq A.injective_G R A.ubar A.u_dag hβ, ← hw]
    calc β * ‖((R.regOp β).comp (A.G.posTypePow p)) w‖
        ≤ β * (‖(R.regOp β).comp (A.G.posTypePow p)‖ * ‖w‖) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ β * (c * β ^ (p - 1) * ‖w‖) := by
          gcongr
          exact hbd hp0 hp1 hβ
      _ = (c * ‖w‖) * (β ^ (1 : ℝ) * β ^ (p - 1)) := by rw [Real.rpow_one]; ring
      _ = c * ‖w‖ * β ^ p := by
          rw [← Real.rpow_add hβ, add_sub_cancel]

/-- Lemma `\ref{th:auxel_1}`, item 3 (low-order smoothness): if `u† ∈ A.G.posTypeLogDomain` and
`1 + A.a ≤ p₀`, then `g₁, g₂, g₃` are `O(φ(β))` as `β → 0⁺`. -/
theorem auxel_1_lowOrder (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {p₀ cStar cS : ℝ} (R : A.G.PosTypeRegFamily p₀ cStar cS) (hp₀ : 1 + A.a ≤ p₀)
    (hu_dag : A.u_dag ∈ A.G.posTypeLogDomain) :
    (fun β : ℝ ↦ auxG1 A.G R A.ubar A.u_dag β) =O[𝓝[>] 0] lowOrderPhi ∧
      (fun β : ℝ ↦ auxG2 A.G R A.a A.ubar A.u_dag β) =O[𝓝[>] 0] lowOrderPhi ∧
      (fun β : ℝ ↦ auxG3 A.G R A.ubar A.u_dag β) =O[𝓝[>] 0] lowOrderPhi := by
  have hubar_log : A.ubar ∈ A.G.posTypeLogDomain := by
    have hr : A.ubar ∈ LinearMap.range (A.G.posTypePow 1 : X →ₗ[ℝ] X) := by
      rw [ContinuousLinearMap.posTypePow_one]
      exact A.ubar_mem_range
    exact A.G.range_posTypePow_le_posTypeLogDomain A.isPositiveType_G zero_lt_one hr
  have hsub_log : A.u_dag - A.ubar ∈ A.G.posTypeLogDomain :=
    Submodule.sub_mem _ hu_dag hubar_log
  refine ⟨?_, ?_, ?_⟩
  · have hO := low_order_rate_residual A.isPositiveType_G R le_rfl R.p0_pos hsub_log
    refine hO.congr (fun β ↦ ?_) (fun β ↦ ?_)
    · rw [auxG1_eq, ContinuousLinearMap.posTypePow_zero, ContinuousLinearMap.id_apply]
    · rw [Real.rpow_zero, one_mul]
  · have ha_lt : A.a < p₀ := by linarith
    obtain ⟨C, hC⟩ := (low_order_rate_residual A.isPositiveType_G R A.a_pos.le ha_lt hsub_log).bound
    refine IsBigO.of_bound C ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hC] with β hβ hbd
    have hphi_pos : 0 < lowOrderPhi β := lowOrderPhi_pos hβ.1 hβ.2
    have hpow_pos : 0 < β ^ A.a := Real.rpow_pos_of_pos hβ.1 A.a
    rw [Real.norm_of_nonneg (auxG2_nonneg _ _ _ _ _ hβ.1.le),
      Real.norm_of_nonneg hphi_pos.le,
      auxG2_eq_comp A.isPositiveType_G R A.a_pos.le A.ubar A.u_dag hβ.1]
    rw [Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (mul_nonneg hpow_pos.le hphi_pos.le)] at hbd
    calc β ^ (-A.a) * ‖((R.residual β).comp (A.G.posTypePow A.a)) (A.u_dag - A.ubar)‖
        ≤ β ^ (-A.a) * (C * (β ^ A.a * lowOrderPhi β)) :=
          mul_le_mul_of_nonneg_left (by simpa only [ContinuousLinearMap.comp_apply] using hbd)
            (Real.rpow_nonneg hβ.1.le _)
      _ = C * ((β ^ (-A.a) * β ^ A.a) * lowOrderPhi β) := by ring
      _ = C * lowOrderPhi β := by
          rw [← Real.rpow_add hβ.1, neg_add_cancel, Real.rpow_zero, one_mul]
  · obtain ⟨C, hC⟩ := (low_order_rate_regOp A.isPositiveType_G R hsub_log).bound
    refine IsBigO.of_bound C ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hC] with β hβ hbd
    have hphi_pos : 0 < lowOrderPhi β := lowOrderPhi_pos hβ.1 hβ.2
    have hlog_pos : 0 < Real.log (1 / β) := Real.log_pos (one_lt_one_div hβ.1 hβ.2)
    rw [Real.norm_of_nonneg (auxG3_nonneg _ _ _ _ hβ.1.le),
      Real.norm_of_nonneg hphi_pos.le,
      auxG3_eq A.injective_G R A.ubar A.u_dag hβ.1]
    rw [Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg hβ.1.le hlog_pos.le))] at hbd
    calc β * ‖R.regOp β (A.u_dag - A.ubar)‖
        ≤ β * (C * (β * Real.log (1 / β))⁻¹) := mul_le_mul_of_nonneg_left hbd hβ.1.le
      _ = C * ((β * β⁻¹) * (Real.log (1 / β))⁻¹) := by rw [mul_inv]; ring
      _ = C * lowOrderPhi β := by
          rw [mul_inv_cancel₀ hβ.1.ne', one_mul, lowOrderPhi_def]

end AuxEl1

/-! ### 4. Lemma `\ref{th:auxel_2}` and Eventual Domain Membership -/

section AuxEl2

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [TopologicalSpace.SeparableSpace Z]
  {eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z}

private lemma tendsto_const_mul_rpow_nhdsGT_zero {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    Tendsto (fun t : ℝ ↦ c * t ^ q) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hpow : Tendsto (fun t : ℝ ↦ t ^ q) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ q)) :=
      (Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto.mono_left nhdsWithin_le_nhds
    simpa [Real.zero_rpow hq.ne'] using hpow.const_mul c
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact mul_pos hc (Real.rpow_pos_of_pos ht q)

private lemma tendsto_lowOrder_param_nhdsGT_zero {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    Tendsto (fun δ : ℝ ↦ c * (δ / lowOrderPhi δ) ^ (1 / a)) (𝓝[>] 0) (𝓝[>] 0) := by
  have heq : (fun δ : ℝ ↦ c * (δ / lowOrderPhi δ) ^ (1 / a)) =
      fun δ : ℝ ↦ c * (lowOrderChiNeg 1 δ) ^ (1 / a) := by
    ext δ
    rw [lowOrderChiNeg_def, Real.rpow_one, lowOrderPhi_def, div_inv_eq_mul]
  rw [heq]
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hpow : Tendsto (fun δ : ℝ ↦ (lowOrderChiNeg 1 δ) ^ (1 / a)) (𝓝[>] 0)
        (𝓝 ((0 : ℝ) ^ (1 / a))) :=
      (Real.continuousAt_rpow_const 0 (1 / a) (Or.inr (one_div_pos.mpr ha).le)).tendsto.comp
        (tendsto_lowOrderChiNeg_zero one_pos)
    simpa only [one_div, Real.zero_rpow (inv_pos.mpr ha).ne', mul_zero] using hpow.const_mul c
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    exact mul_pos hc (Real.rpow_pos_of_pos (lowOrderChiNeg_pos hδ.1 hδ.2) (1 / a))

/-- General pullback helper: whenever `β t → 0⁺` along a filter `l` and
`u† ∈ closure (range G)`, the auxiliary elements `u_{aux, β t}` eventually lie in
`D = DF ∩ range G`. -/
theorem auxElem_mem_D_eventually_of_tendsto
    (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ) {p₀ cStar cS : ℝ}
    (R : A.G.PosTypeRegFamily p₀ cStar cS) (hu_dag : A.u_dag ∈ closure (A.G.range : Set X))
    {ι : Type*} {l : Filter ι} {β : ι → ℝ} (hβ : Tendsto β l (𝓝[>] 0)) :
    ∀ᶠ t in l, auxElem A.G R A.ubar A.u_dag (β t) ∈ A.DF ∧
      auxElem A.G R A.ubar A.u_dag (β t) ∈ LinearMap.range (A.G : X →ₗ[ℝ] X) := by
  have hDF : ∀ᶠ t in l, auxElem A.G R A.ubar A.u_dag (β t) ∈ A.DF :=
    hβ.eventually (auxElem_mem_DF_eventually A R hu_dag)
  have hpos : ∀ᶠ t in l, 0 < β t := hβ.eventually self_mem_nhdsWithin
  filter_upwards [hDF, hpos] with t htDF htpos
  exact ⟨htDF, auxElem_mem_range R A.ubar_mem_range A.u_dag htpos⟩

/-- Eventual membership `u_{aux,β} ∈ DF ∩ range G` as `β → 0⁺`. -/
theorem auxElem_mem_D_eventually (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {p₀ cStar cS : ℝ} (R : A.G.PosTypeRegFamily p₀ cStar cS)
    (hu_dag : A.u_dag ∈ closure (A.G.range : Set X)) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ), auxElem A.G R A.ubar A.u_dag β ∈ A.DF ∧
      auxElem A.G R A.ubar A.u_dag β ∈ LinearMap.range (A.G : X →ₗ[ℝ] X) :=
  auxElem_mem_D_eventually_of_tendsto A R hu_dag tendsto_id

/-- Eventual membership in `DF ∩ range G` for power parameter choices `β(t) = c * t ^ q` with
`c > 0` and `q > 0` (covering `c * δ ^ (1 / a)` and `c * δ ^ (1 / (p + a))`). -/
theorem auxElem_mem_D_eventually_rpow (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {p₀ cStar cS : ℝ} (R : A.G.PosTypeRegFamily p₀ cStar cS)
    (hu_dag : A.u_dag ∈ closure (A.G.range : Set X)) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), auxElem A.G R A.ubar A.u_dag (c * t ^ q) ∈ A.DF ∧
      auxElem A.G R A.ubar A.u_dag (c * t ^ q) ∈ LinearMap.range (A.G : X →ₗ[ℝ] X) :=
  auxElem_mem_D_eventually_of_tendsto A R hu_dag (tendsto_const_mul_rpow_nhdsGT_zero hc hq)

/-- Eventual membership in `DF ∩ range G` for `β(α) = α ^ kappaParam A.r A.a` as `α → 0⁺`. -/
theorem auxElem_mem_D_eventually_kappa (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {p₀ cStar cS : ℝ} (R : A.G.PosTypeRegFamily p₀ cStar cS)
    (hu_dag : A.u_dag ∈ closure (A.G.range : Set X)) :
    ∀ᶠ α in 𝓝[>] (0 : ℝ),
      auxElem A.G R A.ubar A.u_dag (α ^ kappaParam A.r A.a) ∈ A.DF ∧
        auxElem A.G R A.ubar A.u_dag (α ^ kappaParam A.r A.a) ∈
          LinearMap.range (A.G : X →ₗ[ℝ] X) := by
  simpa using auxElem_mem_D_eventually_rpow A R hu_dag one_pos
    (kappaParam_pos A.r_pos A.a_pos)

/-- Eventual membership in `DF ∩ range G` for the low-order parameter choice
`β(δ) = c * (δ / lowOrderPhi δ) ^ (1 / A.a)` as `δ → 0⁺`. -/
theorem auxElem_mem_D_eventually_lowOrder (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {p₀ cStar cS : ℝ} (R : A.G.PosTypeRegFamily p₀ cStar cS)
    (hu_dag : A.u_dag ∈ closure (A.G.range : Set X)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      auxElem A.G R A.ubar A.u_dag (c * (δ / lowOrderPhi δ) ^ (1 / A.a)) ∈ A.DF ∧
        auxElem A.G R A.ubar A.u_dag (c * (δ / lowOrderPhi δ) ^ (1 / A.a)) ∈
          LinearMap.range (A.G : X →ₗ[ℝ] X) :=
  auxElem_mem_D_eventually_of_tendsto A R hu_dag (tendsto_lowOrder_param_nhdsGT_zero hc A.a_pos)

/-- Lemma `\ref{th:auxel_2}`, item 1 (no explicit smoothness): for `u† ∈ closure (range G)`,
`1 + A.a ≤ p₀`, and `c > 0`, choosing `β^*(δ) = c * δ ^ (1 / A.a)` gives
`‖u_{aux,β^*} - u†‖ → 0`, `‖u_{aux,β^*} - u†‖_{-a} = O(δ)`, and
`‖u_{aux,β^*} - ubar‖₁ = o(δ ^ (-(1 / a)))` as `δ → 0⁺`. -/
theorem auxel_2_noSmoothness (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {p₀ cStar cS : ℝ} (R : A.G.PosTypeRegFamily p₀ cStar cS) (hp₀ : 1 + A.a ≤ p₀)
    (hu_dag : A.u_dag ∈ closure (A.G.range : Set X)) {c : ℝ} (hc : 0 < c) :
    let β : ℝ → ℝ := fun δ ↦ c * δ ^ (1 / A.a)
    Tendsto (fun δ : ℝ ↦ ‖auxElem A.G R A.ubar A.u_dag (β δ) - A.u_dag‖) (𝓝[>] 0) (𝓝 0) ∧
      (fun δ : ℝ ↦ A.G.posTypeScaleNorm (-A.a) (auxElem A.G R A.ubar A.u_dag (β δ) - A.u_dag))
        =O[𝓝[>] 0] id ∧
      (fun δ : ℝ ↦ A.G.posTypeScaleNorm 1 (auxElem A.G R A.ubar A.u_dag (β δ) - A.ubar))
        =o[𝓝[>] 0] fun δ ↦ δ ^ (-(1 / A.a)) := by
  intro β
  have hβ : Tendsto β (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_const_mul_rpow_nhdsGT_zero hc (one_div_pos.mpr A.a_pos)
  obtain ⟨h1, _, h3⟩ := auxel_1_noSmoothness A R hp₀ hu_dag
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Function.comp_def, β, auxG1_def] using h1.comp hβ
  · obtain ⟨C, _, hC⟩ := auxG_bounded A R hp₀
    refine IsBigO.of_bound (C * c ^ A.a) ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hβ_pos : 0 < β δ := mul_pos hc (Real.rpow_pos_of_pos hδ (1 / A.a))
    have hβ_pow : (β δ) ^ A.a = c ^ A.a * δ := by
      dsimp [β]
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le,
        one_div_mul_cancel A.a_pos.ne', Real.rpow_one]
    rw [Real.norm_of_nonneg (A.G.posTypeScaleNorm_nonneg (-A.a) _),
      show ‖id δ‖ = δ from Real.norm_of_nonneg hδ.le,
      scaleNorm_neg_auxElem_sub_u_dag A.G R A.a A.ubar A.u_dag hβ_pos, hβ_pow]
    calc auxG2 A.G R A.a A.ubar A.u_dag (β δ) * (c ^ A.a * δ)
        ≤ C * (c ^ A.a * δ) :=
          mul_le_mul_of_nonneg_right (hC hβ_pos).2.1 (mul_nonneg (Real.rpow_nonneg hc.le _) hδ.le)
      _ = C * c ^ A.a * δ := by ring
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), auxG3 A.G R A.ubar A.u_dag (β δ) ≤ ε * c :=
      (h3.comp hβ).eventually (ge_mem_nhds (mul_pos hε hc))
    filter_upwards [self_mem_nhdsWithin, hev] with δ (hδ : 0 < δ) hδ_le
    have hβ_pos : 0 < β δ := mul_pos hc (Real.rpow_pos_of_pos hδ (1 / A.a))
    have hβ_inv : (β δ)⁻¹ = c⁻¹ * δ ^ (-(1 / A.a)) := by
      dsimp [β]
      rw [mul_inv, Real.rpow_neg hδ.le]
    rw [Real.norm_of_nonneg (A.G.posTypeScaleNorm_nonneg 1 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _),
      scaleNorm_one_auxElem_sub_ubar A.G R A.ubar A.u_dag hβ_pos, hβ_inv]
    calc auxG3 A.G R A.ubar A.u_dag (β δ) * (c⁻¹ * δ ^ (-(1 / A.a)))
        ≤ (ε * c) * (c⁻¹ * δ ^ (-(1 / A.a))) :=
          mul_le_mul_of_nonneg_right hδ_le
            (mul_nonneg (inv_nonneg.mpr hc.le) (Real.rpow_nonneg hδ.le _))
      _ = ε * (c * c⁻¹) * δ ^ (-(1 / A.a)) := by ring
      _ = ε * δ ^ (-(1 / A.a)) := by rw [mul_inv_cancel₀ hc.ne', mul_one]

/-- Lemma `\ref{th:auxel_2}`, item 2 (Hölder smoothness): for `0 < p ≤ 1`,
`u† ∈ A.G.posTypeScaleSubmodule p`, `1 + A.a ≤ p₀`, and `c > 0`, choosing
`β^*(δ) = c * δ ^ (1 / (p + A.a))` yields `‖u_{aux,β^*} - u†‖ = O(δ ^ (p / (p + a)))`,
`‖u_{aux,β^*} - u†‖_{-a} = O(δ)`, and `‖u_{aux,β^*} - ubar‖₁ = O(δ ^ (-(1 - p) / (p + a)))`
as `δ → 0⁺`. -/
theorem auxel_2_holder (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {p₀ cStar cS : ℝ} (R : A.G.PosTypeRegFamily p₀ cStar cS) (hp₀ : 1 + A.a ≤ p₀)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hu_dag : A.u_dag ∈ A.G.posTypeScaleSubmodule p)
    {c : ℝ} (hc : 0 < c) :
    let β : ℝ → ℝ := fun δ ↦ c * δ ^ (1 / (p + A.a))
    (fun δ : ℝ ↦ ‖auxElem A.G R A.ubar A.u_dag (β δ) - A.u_dag‖) =O[𝓝[>] 0]
        (fun δ ↦ δ ^ (p / (p + A.a))) ∧
      (fun δ : ℝ ↦ A.G.posTypeScaleNorm (-A.a) (auxElem A.G R A.ubar A.u_dag (β δ) - A.u_dag))
        =O[𝓝[>] 0] id ∧
      (fun δ : ℝ ↦ A.G.posTypeScaleNorm 1 (auxElem A.G R A.ubar A.u_dag (β δ) - A.ubar))
        =O[𝓝[>] 0] fun δ ↦ δ ^ (-(1 - p) / (p + A.a)) := by
  intro β
  have hpa : 0 < p + A.a := add_pos hp0 A.a_pos
  have hβ : Tendsto β (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_const_mul_rpow_nhdsGT_zero hc (one_div_pos.mpr hpa)
  obtain ⟨h1, h2, h3⟩ := auxel_1_holder A R hp₀ hp0 hp1 hu_dag
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := (h1.comp_tendsto hβ).bound
    refine IsBigO.of_bound (C * c ^ p) ?_
    filter_upwards [self_mem_nhdsWithin, hC] with δ (hδ : 0 < δ) hbd
    have hβ_pow : (β δ) ^ p = c ^ p * δ ^ (p / (p + A.a)) := by
      dsimp [β]
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le,
        one_div_mul_eq_div]
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _)]
    rw [Function.comp_apply, auxG1_def, Function.comp_apply,
      Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hδ.le _)) _),
      hβ_pow] at hbd
    exact hbd.trans_eq (by ring)
  · obtain ⟨C, hC⟩ := (h2.comp_tendsto hβ).bound
    refine IsBigO.of_bound (C * c ^ (p + A.a)) ?_
    filter_upwards [self_mem_nhdsWithin, hC] with δ (hδ : 0 < δ) hbd
    have hβ_pos : 0 < β δ := mul_pos hc (Real.rpow_pos_of_pos hδ (1 / (p + A.a)))
    have hβ_p : (β δ) ^ p = c ^ p * δ ^ (p / (p + A.a)) := by
      dsimp [β]
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le,
        one_div_mul_eq_div]
    have hβ_a : (β δ) ^ A.a = c ^ A.a * δ ^ (A.a / (p + A.a)) := by
      dsimp [β]
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le,
        one_div_mul_eq_div]
    rw [Function.comp_apply, Function.comp_apply,
      Real.norm_of_nonneg (auxG2_nonneg _ _ _ _ _ hβ_pos.le),
      Real.norm_of_nonneg (Real.rpow_nonneg hβ_pos.le _)] at hbd
    rw [Real.norm_of_nonneg (A.G.posTypeScaleNorm_nonneg (-A.a) _),
      show ‖id δ‖ = δ from Real.norm_of_nonneg hδ.le,
      scaleNorm_neg_auxElem_sub_u_dag A.G R A.a A.ubar A.u_dag hβ_pos]
    calc auxG2 A.G R A.a A.ubar A.u_dag (β δ) * (β δ) ^ A.a
        ≤ (C * (β δ) ^ p) * (β δ) ^ A.a := mul_le_mul_of_nonneg_right hbd
          (Real.rpow_nonneg hβ_pos.le _)
      _ = C * ((c ^ p * c ^ A.a) * (δ ^ (p / (p + A.a)) * δ ^ (A.a / (p + A.a)))) := by
          rw [hβ_p, hβ_a]; ring
      _ = C * (c ^ (p + A.a) * δ) := by
          rw [← Real.rpow_add hc, ← Real.rpow_add hδ, ← add_div, div_self hpa.ne', Real.rpow_one]
      _ = C * c ^ (p + A.a) * δ := by ring
  · obtain ⟨C, hC⟩ := (h3.comp_tendsto hβ).bound
    refine IsBigO.of_bound (C * c ^ (p - 1)) ?_
    filter_upwards [self_mem_nhdsWithin, hC] with δ (hδ : 0 < δ) hbd
    have hβ_pos : 0 < β δ := mul_pos hc (Real.rpow_pos_of_pos hδ (1 / (p + A.a)))
    have hβ_p : (β δ) ^ p = c ^ p * δ ^ (p / (p + A.a)) := by
      dsimp [β]
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le,
        one_div_mul_eq_div]
    have hβ_inv : (β δ)⁻¹ = c⁻¹ * δ ^ (-(1 / (p + A.a))) := by
      dsimp [β]
      rw [mul_inv, Real.rpow_neg hδ.le]
    rw [Function.comp_apply, Function.comp_apply,
      Real.norm_of_nonneg (auxG3_nonneg _ _ _ _ hβ_pos.le),
      Real.norm_of_nonneg (Real.rpow_nonneg hβ_pos.le _)] at hbd
    rw [Real.norm_of_nonneg (A.G.posTypeScaleNorm_nonneg 1 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _),
      scaleNorm_one_auxElem_sub_ubar A.G R A.ubar A.u_dag hβ_pos]
    calc auxG3 A.G R A.ubar A.u_dag (β δ) * (β δ)⁻¹
        ≤ (C * (β δ) ^ p) * (β δ)⁻¹ := mul_le_mul_of_nonneg_right hbd (inv_pos.mpr hβ_pos).le
      _ = C * ((c ^ p * c⁻¹) * (δ ^ (p / (p + A.a)) * δ ^ (-(1 / (p + A.a))))) := by
          rw [hβ_p, hβ_inv]; ring
      _ = C * (c ^ (p - 1) * δ ^ (-(1 - p) / (p + A.a))) := by
          rw [← Real.rpow_neg_one c, ← Real.rpow_add hc, ← Real.rpow_add hδ, ← sub_eq_add_neg]
          congr 2
          ring_nf
      _ = C * c ^ (p - 1) * δ ^ (-(1 - p) / (p + A.a)) := by ring

/-- Lemma `\ref{th:auxel_2}`, item 3 (low-order smoothness): for `u† ∈ A.G.posTypeLogDomain`,
`1 + A.a ≤ p₀`, and `c > 0`, choosing `β^*(δ) = c * (δ / φ(δ)) ^ (1 / A.a)` yields
`‖u_{aux,β^*} - u†‖ = O(φ(δ))`, `‖u_{aux,β^*} - u†‖_{-a} = O(δ)`, and
`‖u_{aux,β^*} - ubar‖₁ = O(δ ^ (-(1 / a)) * φ(δ) ^ (1 + 1 / a))` as `δ → 0⁺`. -/
theorem auxel_2_lowOrder (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {p₀ cStar cS : ℝ} (R : A.G.PosTypeRegFamily p₀ cStar cS) (hp₀ : 1 + A.a ≤ p₀)
    (hu_dag : A.u_dag ∈ A.G.posTypeLogDomain) {c : ℝ} (hc : 0 < c) :
    let β : ℝ → ℝ := fun δ ↦ c * (δ / lowOrderPhi δ) ^ (1 / A.a)
    (fun δ : ℝ ↦ ‖auxElem A.G R A.ubar A.u_dag (β δ) - A.u_dag‖) =O[𝓝[>] 0] lowOrderPhi ∧
      (fun δ : ℝ ↦ A.G.posTypeScaleNorm (-A.a) (auxElem A.G R A.ubar A.u_dag (β δ) - A.u_dag))
        =O[𝓝[>] 0] id ∧
      (fun δ : ℝ ↦ A.G.posTypeScaleNorm 1 (auxElem A.G R A.ubar A.u_dag (β δ) - A.ubar))
        =O[𝓝[>] 0] fun δ ↦ δ ^ (-(1 / A.a)) * lowOrderPhi δ ^ (1 + 1 / A.a) := by
  intro β
  have hβ : Tendsto β (𝓝[>] 0) (𝓝[>] 0) := tendsto_lowOrder_param_nhdsGT_zero hc A.a_pos
  obtain ⟨t₁, ht₁, c₁, hc₁, hphi_cmp⟩ :=
    exists_lowOrderPhi_comp_mul_lowOrderChiNeg_rpow_le one_pos (one_div_pos.mpr A.a_pos) hc
  have hphi_O : (fun δ ↦ lowOrderPhi (β δ)) =O[𝓝[>] 0] lowOrderPhi := by
    refine IsBigO.of_bound c₁ ?_
    filter_upwards [Ioo_mem_nhdsGT ht₁.1] with δ hδ
    have hδ_mem : δ ∈ Ioc 0 t₁ := ⟨hδ.1, hδ.2.le⟩
    have hβ_eq : β δ = c * lowOrderChiNeg 1 δ ^ (1 / A.a) := by
      dsimp [β]
      rw [lowOrderChiNeg_def, Real.rpow_one, lowOrderPhi_def, div_inv_eq_mul]
    obtain ⟨hβ_mem, hle⟩ := hphi_cmp δ hδ_mem
    rw [← hβ_eq] at hβ_mem hle
    have hphi_β_pos : 0 < lowOrderPhi (β δ) := lowOrderPhi_pos hβ_mem.1 hβ_mem.2
    have hphi_δ_pos : 0 < lowOrderPhi δ := lowOrderPhi_pos hδ.1 (hδ.2.trans ht₁.2)
    rw [Real.norm_of_nonneg hphi_β_pos.le, Real.norm_of_nonneg hphi_δ_pos.le]
    exact hle
  obtain ⟨h1, h2, h3⟩ := auxel_1_lowOrder A R hp₀ hu_dag
  have hg1_O : (fun δ ↦ auxG1 A.G R A.ubar A.u_dag (β δ)) =O[𝓝[>] 0] lowOrderPhi :=
    (h1.comp_tendsto hβ).trans hphi_O
  have hg2_O : (fun δ ↦ auxG2 A.G R A.a A.ubar A.u_dag (β δ)) =O[𝓝[>] 0] lowOrderPhi :=
    (h2.comp_tendsto hβ).trans hphi_O
  have hg3_O : (fun δ ↦ auxG3 A.G R A.ubar A.u_dag (β δ)) =O[𝓝[>] 0] lowOrderPhi :=
    (h3.comp_tendsto hβ).trans hphi_O
  refine ⟨?_, ?_, ?_⟩
  · simpa only [auxG1_def] using hg1_O
  · obtain ⟨C, hC⟩ := hg2_O.bound
    refine IsBigO.of_bound (C * c ^ A.a) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hC] with δ hδ hbd
    have hphi_pos : 0 < lowOrderPhi δ := lowOrderPhi_pos hδ.1 hδ.2
    have hdiv_pos : 0 < δ / lowOrderPhi δ := div_pos hδ.1 hphi_pos
    have hβ_pos : 0 < β δ := mul_pos hc (Real.rpow_pos_of_pos hdiv_pos (1 / A.a))
    have hβ_pow : (β δ) ^ A.a = c ^ A.a * (δ / lowOrderPhi δ) := by
      dsimp [β]
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg hdiv_pos.le _), ← Real.rpow_mul hdiv_pos.le,
        one_div_mul_cancel A.a_pos.ne', Real.rpow_one]
    rw [Real.norm_of_nonneg (auxG2_nonneg _ _ _ _ _ hβ_pos.le),
      Real.norm_of_nonneg hphi_pos.le] at hbd
    rw [Real.norm_of_nonneg (A.G.posTypeScaleNorm_nonneg (-A.a) _),
      show ‖id δ‖ = δ from Real.norm_of_nonneg hδ.1.le,
      scaleNorm_neg_auxElem_sub_u_dag A.G R A.a A.ubar A.u_dag hβ_pos, hβ_pow]
    calc auxG2 A.G R A.a A.ubar A.u_dag (β δ) * (c ^ A.a * (δ / lowOrderPhi δ))
        ≤ (C * lowOrderPhi δ) * (c ^ A.a * (δ / lowOrderPhi δ)) :=
          mul_le_mul_of_nonneg_right hbd (mul_nonneg (Real.rpow_nonneg hc.le _) hdiv_pos.le)
      _ = C * c ^ A.a * (δ * (lowOrderPhi δ / lowOrderPhi δ)) := by ring
      _ = C * c ^ A.a * δ := by rw [div_self hphi_pos.ne', mul_one]
  · obtain ⟨C, hC⟩ := hg3_O.bound
    refine IsBigO.of_bound (C * c⁻¹) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hC] with δ hδ hbd
    have hphi_pos : 0 < lowOrderPhi δ := lowOrderPhi_pos hδ.1 hδ.2
    have hdiv_pos : 0 < δ / lowOrderPhi δ := div_pos hδ.1 hphi_pos
    have hβ_pos : 0 < β δ := mul_pos hc (Real.rpow_pos_of_pos hdiv_pos (1 / A.a))
    have hβ_inv : (β δ)⁻¹ = c⁻¹ * (δ ^ (-(1 / A.a)) * lowOrderPhi δ ^ (1 / A.a)) := by
      dsimp [β]
      rw [mul_inv, Real.div_rpow hδ.1.le hphi_pos.le, inv_div, div_eq_mul_inv,
        Real.rpow_neg hδ.1.le]
      ring
    rw [Real.norm_of_nonneg (auxG3_nonneg _ _ _ _ hβ_pos.le),
      Real.norm_of_nonneg hphi_pos.le] at hbd
    rw [Real.norm_of_nonneg (A.G.posTypeScaleNorm_nonneg 1 _),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hδ.1.le _)
        (Real.rpow_nonneg hphi_pos.le _)),
      scaleNorm_one_auxElem_sub_ubar A.G R A.ubar A.u_dag hβ_pos, hβ_inv]
    calc auxG3 A.G R A.ubar A.u_dag (β δ) *
          (c⁻¹ * (δ ^ (-(1 / A.a)) * lowOrderPhi δ ^ (1 / A.a)))
        ≤ (C * lowOrderPhi δ) * (c⁻¹ * (δ ^ (-(1 / A.a)) * lowOrderPhi δ ^ (1 / A.a))) :=
          mul_le_mul_of_nonneg_right hbd (mul_nonneg (inv_nonneg.mpr hc.le)
            (mul_nonneg (Real.rpow_nonneg hδ.1.le _) (Real.rpow_nonneg hphi_pos.le _)))
      _ = C * c⁻¹ * (δ ^ (-(1 / A.a)) * (lowOrderPhi δ ^ (1 : ℝ) * lowOrderPhi δ ^ (1 / A.a))) :=
          by rw [Real.rpow_one]; ring
      _ = C * c⁻¹ * (δ ^ (-(1 / A.a)) * lowOrderPhi δ ^ (1 + 1 / A.a)) := by
          rw [← Real.rpow_add hphi_pos]

end AuxEl2

end Papers.arxiv_2305_00232
