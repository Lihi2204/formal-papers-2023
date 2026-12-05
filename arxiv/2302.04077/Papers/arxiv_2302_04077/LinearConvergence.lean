/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andersen Ang, Hans De Sterck, Stephen
   Vavasis, "MGProx: A Nonsmooth Multigrid Proximal Gradient Method with Adaptive Restriction
   for Strongly Convex Optimization", arXiv:2302.04077, https://arxiv.org/abs/2302.04077, DOI:
   https://doi.org/10.1137/23m1552140. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04077.CoarseDescent

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Strong

/-!
# Proximal Polyak–Łojasiewicz Dominance and Linear Convergence of MGProx

Formalizes Section 2.5.6 (`2mgprox.tex:1200–1299`) and Remark 1.1 (`1intro.tex:196`) of Ang,
De Sterck, and Vavasis (`arXiv:2302.04077`), proving global linear objective and iterate
convergence for two-level `MGProx` and smooth `MGOPT` on complete real Hilbert spaces:

1. **Proximal-gradient dominance** (`proxGradSubproblemObj`,
   `proxGradDominance`): global attainment and `BddBelow` at `TauCeti.proxGradStep`
   for $\gamma = 1 / \alpha$, dominance over `‖TauCeti.gradMapping‖ ^ 2`, nonnegativity, smooth
   collapse $\mathcal{D}_0(x, \alpha) = \|\nabla f(x)\|^2$, and proximal sufficient descent.
2. **Proximal Polyak–Łojasiewicz condition** (`IsProxPolyakLojasiewicz`): equivalence
   with `TauCeti.IsPolyakLojasiewicz` at $\psi = 0$, nonconvex smooth separation on $\mathbb{R}$
   via `TauCeti.plNonconvexWitness`, and `[Nontrivial]` positive/negative witnesses.
3. **Karimi–Nutini–Schmidt theorem under standard Lean axioms**: $\mu_0 \le L_0$ and rate bounds
   on nontrivial spaces (`le_of_strongConvexOn_hasLipschitzGrad`), and direct derivation of
   `IsProxPolyakLojasiewicz` from $\mu_0$-strong convexity and $L_0$-smoothness
   (`isProxPolyakLojasiewicz_of_strongConvexOn`).
4. **Global linear convergence of `MGProx` and `MGOPT`**: linear objective decay under
   `IsProxPolyakLojasiewicz` and directly under strong convexity, real-valued regularizer form,
   R-linear iterate contraction, asymptotic limits, and smooth `MGOPT` corollaries ($\psi_0 = 0$).

## Main declarations

* `proxGradSubproblemObj`, `proxGradDominance`,
  `isLeast_proxGradSubproblemObj_proxGradStep`,
  `bddBelow_range_proxGradSubproblemObj`,
  `proxGradDominance_eq_at_proxGradStep`,
  `proxGradDominance_ge_norm_gradMapping_sq`, `proxGradDominance_nonneg`,
  `proxGradDominance_zero_regularizer`,
  `proxGradDominance_compositeObj_proxGradStep_le`.
* `IsProxPolyakLojasiewicz`,
  `isProxPolyakLojasiewicz_zero_regularizer_iff`,
  `isProxPolyakLojasiewicz_plNonconvexWitness`,
  `isProxPolyakLojasiewicz_exists_and_not_exists`,
  `le_of_strongConvexOn_hasLipschitzGrad`,
  `isProxPolyakLojasiewicz_of_strongConvexOn`.
* `IsMGProxIterSeq.compositeObj_succ_sub_le_of_proxPL`,
  `IsMGProxIterSeq.compositeObj_sub_le_pow_mul_of_isProxPolyakLojasiewicz`,
  `IsMGProxIterSeq.compositeObj_sub_le_one_sub_div_pow_mul`,
  `IsMGProxIterSeq.add_sub_le_one_sub_div_pow_mul`,
  `IsMGProxIterSeq.norm_sub_sq_le_one_sub_div_pow_mul`,
  `IsMGProxIterSeq.tendsto_compositeObj_atTop`,
  `IsMGProxIterSeq.tendsto_iter_atTop`,
  `mgopt_sub_le_one_sub_div_pow_mul`, `mgopt_tendsto_iter_atTop`.

## Source correspondence

Read against `arXiv:2302.04077`:
* `2mgprox.tex` (`\label{def:ProxPL}`, lines 1202–1231):
  `proxGradSubproblemObj`, `proxGradDominance`,
  `isLeast_proxGradSubproblemObj_proxGradStep`,
  `bddBelow_range_proxGradSubproblemObj`,
  `proxGradDominance_eq_at_proxGradStep`,
  `proxGradDominance_zero_regularizer`, `IsProxPolyakLojasiewicz`,
  `isProxPolyakLojasiewicz_of_strongConvexOn`.
* `2mgprox.tex` (`\label{thm:mgprox_converge_proxPL}`, lines 1237–1297; 1-based $x_0^1 \mapsto
  x_0^{k+1}$ corresponds to 0-based `x₀ 0 ↦ x₀ k`):
  `proxGradDominance_compositeObj_proxGradStep_le`,
  `le_of_strongConvexOn_hasLipschitzGrad`,
  `IsMGProxIterSeq.compositeObj_succ_sub_le_of_proxPL`,
  `IsMGProxIterSeq.compositeObj_sub_le_pow_mul_of_isProxPolyakLojasiewicz`,
  `IsMGProxIterSeq.compositeObj_sub_le_one_sub_div_pow_mul`,
  `IsMGProxIterSeq.add_sub_le_one_sub_div_pow_mul`,
  `IsMGProxIterSeq.norm_sub_sq_le_one_sub_div_pow_mul`,
  `IsMGProxIterSeq.tendsto_compositeObj_atTop`,
  `IsMGProxIterSeq.tendsto_iter_atTop`.
* `1intro.tex` (Remark 1.1, line 196): `mgopt_sub_le_one_sub_div_pow_mul`,
  `mgopt_tendsto_iter_atTop`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2302_04077

/-! ### 1. Proximal-gradient subproblem and dominance functional -/

section ProxGradDominance

section InnerSpace

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]

/-- Quadratic-plus-regularizer model objective
`α / 2 * ‖z - x‖ ^ 2 + ⟪z - x, grad_f x⟫_ℝ + (ψ z).toReal - (ψ x).toReal`. -/
def proxGradSubproblemObj (grad_f : H₀ → H₀) (ψ : H₀ → EReal) (α : ℝ) (x z : H₀) : ℝ :=
  α / 2 * ‖z - x‖ ^ 2 + ⟪z - x, grad_f x⟫_ℝ + (ψ z).toReal - (ψ x).toReal

/-- Defining formula for `proxGradSubproblemObj`. -/
theorem proxGradSubproblemObj_def (grad_f : H₀ → H₀) (ψ : H₀ → EReal) (α : ℝ) (x z : H₀) :
    proxGradSubproblemObj grad_f ψ α x z =
      α / 2 * ‖z - x‖ ^ 2 + ⟪z - x, grad_f x⟫_ℝ + (ψ z).toReal - (ψ x).toReal := rfl

@[simp, grind =]
theorem proxGradSubproblemObj_apply (grad_f : H₀ → H₀) (ψ : H₀ → EReal) (α : ℝ) (x z : H₀) :
    proxGradSubproblemObj grad_f ψ α x z =
      α / 2 * ‖z - x‖ ^ 2 + ⟪z - x, grad_f x⟫_ℝ + (ψ z).toReal - (ψ x).toReal := rfl

/-- At `z = x`, `proxGradSubproblemObj grad_f ψ α x x` vanishes identically. -/
@[grind =]
theorem proxGradSubproblemObj_self (grad_f : H₀ → H₀) (ψ : H₀ → EReal) (α : ℝ) (x : H₀) :
    proxGradSubproblemObj grad_f ψ α x x = 0 := by simp

/-- Proximal-gradient dominance functional
`-2 * α * ⨅ z : {z : H₀ // ψ z ≠ ⊤}, proxGradSubproblemObj grad_f ψ α x z`. -/
def proxGradDominance (grad_f : H₀ → H₀) (ψ : H₀ → EReal) (α : ℝ) (x : H₀) : ℝ :=
  -2 * α * ⨅ z : {z : H₀ // ψ z ≠ ⊤}, proxGradSubproblemObj grad_f ψ α x z

/-- Defining formula for `proxGradDominance`. -/
theorem proxGradDominance_def (grad_f : H₀ → H₀) (ψ : H₀ → EReal) (α : ℝ) (x : H₀) :
    proxGradDominance grad_f ψ α x =
      -2 * α * ⨅ z : {z : H₀ // ψ z ≠ ⊤}, proxGradSubproblemObj grad_f ψ α x z := rfl

/-- Real-valued regularizer simplification of `proxGradDominance` over `H₀`. -/
@[simp]
theorem proxGradDominance_coe (grad_f : H₀ → H₀) (g : H₀ → ℝ) (α : ℝ) (x : H₀) :
    proxGradDominance grad_f (fun z ↦ (g z : EReal)) α x =
      -2 * α * ⨅ z : H₀, (α / 2 * ‖z - x‖ ^ 2 + ⟪z - x, grad_f x⟫_ℝ + g z - g x) := by
  rw [proxGradDominance_def]; congr 1
  exact Equiv.iInf_congr (Equiv.subtypeUnivEquiv fun z : H₀ ↦ EReal.coe_ne_top (g z)) fun _ ↦ by
    simp

/-- For zero regularizer `ψ = 0` and `0 < α`, `proxGradDominance grad_f 0 α x = ‖grad_f x‖ ^ 2`. -/
@[simp, grind =]
theorem proxGradDominance_zero_regularizer (grad_f : H₀ → H₀) {α : ℝ} (hα : 0 < α) (x : H₀) :
    proxGradDominance grad_f 0 α x = ‖grad_f x‖ ^ 2 := by
  have hα_ne : α ≠ 0 := hα.ne'
  have hleast : IsLeast (Set.range fun z : {z : H₀ // (0 : H₀ → EReal) z ≠ ⊤} ↦
      proxGradSubproblemObj grad_f 0 α x z.1) (-(1 / (2 * α)) * ‖grad_f x‖ ^ 2) := by
    refine ⟨⟨⟨x - (1 / α) • grad_f x, EReal.zero_ne_top⟩, ?_⟩, fun _ ⟨z, hz⟩ ↦ ?_⟩
    · simp only [proxGradSubproblemObj_apply, Pi.zero_apply, EReal.toReal_zero, add_zero, sub_zero,
        sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / α),
        mul_pow, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp; ring
    · rw [← hz]; simp only [proxGradSubproblemObj_apply, Pi.zero_apply, EReal.toReal_zero,
        add_zero, sub_zero]
      have hsq : 0 ≤ α / 2 * ‖(z.1 - x) + (1 / α) • grad_f x‖ ^ 2 := by positivity
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (by positivity), mul_pow] at hsq
      have hexp : α / 2 * (‖z.1 - x‖ ^ 2 + 2 * (1 / α * ⟪z.1 - x, grad_f x⟫_ℝ) +
          (1 / α) ^ 2 * ‖grad_f x‖ ^ 2) =
          α / 2 * ‖z.1 - x‖ ^ 2 + ⟪z.1 - x, grad_f x⟫_ℝ + 1 / (2 * α) * ‖grad_f x‖ ^ 2 := by
        field_simp
      linarith
  rw [proxGradDominance_def, iInf, hleast.csInf_eq]; field_simp

end InnerSpace

section CompleteHilbert

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]

/-- Strong quadratic optimality of `TauCeti.proxGradStep` for `proxGradSubproblemObj` when `0 < α`
and `(γ : ℝ) = 1 / α` against every `z` with `ψ z ≠ ⊤`. -/
theorem proxGradSubproblemObj_proxGradStep_add_le (grad_f : H₀ → H₀) {ψ : H₀ → EReal} {α : ℝ}
    {γ : ℝ≥0} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ p.1 ≤ p.2}) (hα : 0 < α) (hγ : (γ : ℝ) = 1 / α)
    (x : H₀) {z : H₀} (hz : ψ z ≠ ⊤) :
    proxGradSubproblemObj grad_f ψ α x (TauCeti.proxGradStep grad_f ψ γ x) +
        α / 2 * ‖z - TauCeti.proxGradStep grad_f ψ γ x‖ ^ 2 ≤
      proxGradSubproblemObj grad_f ψ α x z := by
  have hγ_pos : 0 < γ := NNReal.coe_pos.1 (hγ ▸ one_div_pos.2 hα)
  set yPlus := TauCeti.proxGradStep grad_f ψ γ x
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₀)
    (TauCeti.gradMapping_sub_mem_subdifferential grad_f hψ hlsc hconv hγ_pos x) hz
  rw [innerₗ_apply_apply, TauCeti.gradMapping_of_pos grad_f ψ hγ_pos x, hγ, one_div, inv_inv,
    inner_sub_right, real_inner_smul_right] at hsub
  change (ψ yPlus).toReal + (α * ⟪z - yPlus, x - yPlus⟫_ℝ - ⟪z - yPlus, grad_f x⟫_ℝ) ≤
    (ψ z).toReal at hsub
  have hg_split : ⟪z - yPlus, grad_f x⟫_ℝ = ⟪z - x, grad_f x⟫_ℝ - ⟪yPlus - x, grad_f x⟫_ℝ := by
    rw [← inner_sub_left, show (z - x) - (yPlus - x) = z - yPlus by abel]
  have hthree : 2 * ⟪z - yPlus, x - yPlus⟫_ℝ =
      ‖z - yPlus‖ ^ 2 + ‖yPlus - x‖ ^ 2 - ‖z - x‖ ^ 2 := by
    have hexp := norm_sub_sq_real (z - yPlus) (x - yPlus)
    rw [show z - yPlus - (x - yPlus) = z - x by abel, norm_sub_rev x yPlus] at hexp; linarith
  rw [proxGradSubproblemObj_def, proxGradSubproblemObj_def]
  have hα_prod : α * ⟪z - yPlus, x - yPlus⟫_ℝ = α / 2 * (2 * ⟪z - yPlus, x - yPlus⟫_ℝ) := by ring
  rw [hα_prod, hthree, hg_split] at hsub; linarith

/-- Global attainment of the proximal-gradient subproblem infimum on `{z : H₀ // ψ z ≠ ⊤}` at
`TauCeti.proxGradStep grad_f ψ γ x` when `0 < α` and `(γ : ℝ) = 1 / α`. -/
theorem isLeast_proxGradSubproblemObj_proxGradStep (grad_f : H₀ → H₀) {ψ : H₀ → EReal} {α : ℝ}
    {γ : ℝ≥0} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ p.1 ≤ p.2}) (hα : 0 < α) (hγ : (γ : ℝ) = 1 / α) (x : H₀) :
    IsLeast (Set.range fun z : {z : H₀ // ψ z ≠ ⊤} ↦ proxGradSubproblemObj grad_f ψ α x z.1)
      (proxGradSubproblemObj grad_f ψ α x (TauCeti.proxGradStep grad_f ψ γ x)) := by
  have hγ_pos : 0 < γ := NNReal.coe_pos.1 (hγ ▸ one_div_pos.2 hα)
  refine ⟨⟨⟨TauCeti.proxGradStep grad_f ψ γ x,
      TauCeti.apply_proxGradStep_ne_top grad_f hψ hlsc hconv hγ_pos x⟩, rfl⟩, fun _ ⟨z, hz⟩ ↦ ?_⟩
  rw [← hz]
  linarith [proxGradSubproblemObj_proxGradStep_add_le grad_f hψ hlsc hconv hα hγ x z.2,
    show 0 ≤ α / 2 * ‖z.1 - TauCeti.proxGradStep grad_f ψ γ x‖ ^ 2 by positivity]

/-- Lower boundedness of `proxGradSubproblemObj grad_f ψ α x` over `{z : H₀ // ψ z ≠ ⊤}`. -/
theorem bddBelow_range_proxGradSubproblemObj (grad_f : H₀ → H₀) {ψ : H₀ → EReal} {α : ℝ}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ p.1 ≤ p.2}) (hα : 0 < α) (x : H₀) :
    BddBelow (Set.range fun z : {z : H₀ // ψ z ≠ ⊤} ↦ proxGradSubproblemObj grad_f ψ α x z.1) :=
  (isLeast_proxGradSubproblemObj_proxGradStep grad_f hψ hlsc hconv hα
    (γ := Real.toNNReal (1 / α)) (Real.coe_toNNReal _ (by positivity)) x).bddBelow

/-- Evaluation of `proxGradDominance` at `TauCeti.proxGradStep grad_f ψ γ x` (`γ = 1 / α`). -/
theorem proxGradDominance_eq_at_proxGradStep (grad_f : H₀ → H₀) {ψ : H₀ → EReal} {α : ℝ}
    {γ : ℝ≥0} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ p.1 ≤ p.2}) (hα : 0 < α) (hγ : (γ : ℝ) = 1 / α) (x : H₀) :
    proxGradDominance grad_f ψ α x =
      -2 * α * proxGradSubproblemObj grad_f ψ α x (TauCeti.proxGradStep grad_f ψ γ x) := by
  rw [proxGradDominance_def, iInf,
    (isLeast_proxGradSubproblemObj_proxGradStep grad_f hψ hlsc hconv hα hγ x).csInf_eq]

/-- For `0 < α`, `(γ : ℝ) = 1 / α`, and `ψ x ≠ ⊤`, `proxGradDominance grad_f ψ α x` dominates
`‖TauCeti.gradMapping grad_f ψ γ x‖ ^ 2`. -/
theorem proxGradDominance_ge_norm_gradMapping_sq (grad_f : H₀ → H₀) {ψ : H₀ → EReal} {α : ℝ}
    {γ : ℝ≥0} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ p.1 ≤ p.2}) (hα : 0 < α) (hγ : (γ : ℝ) = 1 / α)
    {x : H₀} (hx : ψ x ≠ ⊤) :
    ‖TauCeti.gradMapping grad_f ψ γ x‖ ^ 2 ≤ proxGradDominance grad_f ψ α x := by
  have hγ_pos : 0 < γ := NNReal.coe_pos.1 (hγ ▸ one_div_pos.2 hα)
  have hle := proxGradSubproblemObj_proxGradStep_add_le grad_f hψ hlsc hconv hα hγ x hx
  rw [proxGradSubproblemObj_self, norm_sub_rev] at hle
  rw [proxGradDominance_eq_at_proxGradStep grad_f hψ hlsc hconv hα hγ x]
  have hmul : α ^ 2 * ‖TauCeti.proxGradStep grad_f ψ γ x - x‖ ^ 2 =
      ‖TauCeti.gradMapping grad_f ψ γ x‖ ^ 2 := by
    have : α ≠ 0 := hα.ne'
    rw [TauCeti.norm_proxGradStep_sub_eq grad_f ψ hγ_pos x, hγ, mul_pow]; field_simp
  nlinarith

/-- Nonnegativity of `proxGradDominance` at `x` with `ψ x ≠ ⊤` and `0 < α`. -/
theorem proxGradDominance_nonneg (grad_f : H₀ → H₀) {ψ : H₀ → EReal} {α : ℝ}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ p.1 ≤ p.2}) (hα : 0 < α) {x : H₀} (hx : ψ x ≠ ⊤) :
    0 ≤ proxGradDominance grad_f ψ α x :=
  (sq_nonneg _).trans (proxGradDominance_ge_norm_gradMapping_sq grad_f hψ hlsc hconv hα
    (γ := Real.toNNReal (1 / α)) (Real.coe_toNNReal _ (by positivity)) hx)

/-- **Proximal-gradient sufficient descent via `proxGradDominance`** at stepsize `1 / L₀`. -/
theorem proxGradDominance_compositeObj_proxGradStep_le {f₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀}
    {ψ₀ : H₀ → EReal} {L₀ : ℝ} {γ₀ : ℝ≥0} (hψ₀ : TauCeti.IsProper ψ₀)
    (hlsc : LowerSemicontinuous ψ₀) (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2})
    (hf₀ : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀) (hL₀ : 0 < L₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀)
    {x : H₀} (hx : ψ₀ x ≠ ⊤) :
    TauCeti.compositeObj f₀ ψ₀ (TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ x) ≤
      TauCeti.compositeObj f₀ ψ₀ x - 1 / (2 * L₀) * proxGradDominance grad_f₀ ψ₀ L₀ x := by
  have hγ₀_pos : 0 < γ₀ := NNReal.coe_pos.1 (hγ₀ ▸ one_div_pos.2 hL₀)
  set yPlus := TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ x
  have hy_top := TauCeti.apply_proxGradStep_ne_top grad_f₀ hψ₀ hlsc hconv hγ₀_pos x
  have hsm : f₀ yPlus ≤ f₀ x + ⟪yPlus - x, grad_f₀ x⟫_ℝ + L₀ / 2 * ‖yPlus - x‖ ^ 2 := by
    rw [real_inner_comm]; exact hf₀.apply_le_add_inner_add_div_norm_sq x yPlus
  have hereal : TauCeti.erealCompositeObj f₀ ψ₀ yPlus ≤ TauCeti.erealCompositeObj f₀ ψ₀ x +
      ((proxGradSubproblemObj grad_f₀ ψ₀ L₀ x yPlus : ℝ) : EReal) := by
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ₀.ne_bot yPlus) hy_top,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ₀.ne_bot x) hx, ← EReal.coe_add,
      EReal.coe_le_coe_iff, TauCeti.compositeObj_def, TauCeti.compositeObj_def,
      proxGradSubproblemObj_def]; linarith
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ₀.ne_bot yPlus) hy_top,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ₀.ne_bot x) hx, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hereal
  rw [proxGradDominance_eq_at_proxGradStep grad_f₀ hψ₀ hlsc hconv hL₀ hγ₀ x]
  have hcancel : 1 / (2 * L₀) * (-2 * L₀ * proxGradSubproblemObj grad_f₀ ψ₀ L₀ x yPlus) =
      -proxGradSubproblemObj grad_f₀ ψ₀ L₀ x yPlus := by
    have : L₀ ≠ 0 := hL₀.ne'; field_simp
  linarith

end CompleteHilbert

end ProxGradDominance

/-! ### 2. Proximal Polyak–Łojasiewicz condition and nonconvex separation -/

section ProxPolyakLojasiewicz

section DefsAndSmoothEquiv

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]

/-- **Proximal Polyak–Łojasiewicz condition**: `0 < μ`, `0 < L`, `FStar` lower-bounds
`TauCeti.compositeObj f ψ` on `{z | ψ z ≠ ⊤}`, and `2 * μ * (compositeObj f ψ x - FStar) ≤
proxGradDominance grad_f ψ L x` whenever `ψ x ≠ ⊤`. -/
def IsProxPolyakLojasiewicz (μ L : ℝ) (f : H₀ → ℝ) (grad_f : H₀ → H₀) (ψ : H₀ → EReal)
    (FStar : ℝ) : Prop :=
  0 < μ ∧ 0 < L ∧ (∀ z, ψ z ≠ ⊤ → FStar ≤ TauCeti.compositeObj f ψ z) ∧
    ∀ x, ψ x ≠ ⊤ → 2 * μ * (TauCeti.compositeObj f ψ x - FStar) ≤ proxGradDominance grad_f ψ L x

/-- Defining formula for `IsProxPolyakLojasiewicz`. -/
theorem isProxPolyakLojasiewicz_def (μ L : ℝ) (f : H₀ → ℝ) (grad_f : H₀ → H₀) (ψ : H₀ → EReal)
    (FStar : ℝ) :
    IsProxPolyakLojasiewicz μ L f grad_f ψ FStar =
      (0 < μ ∧ 0 < L ∧ (∀ z, ψ z ≠ ⊤ → FStar ≤ TauCeti.compositeObj f ψ z) ∧
        ∀ x, ψ x ≠ ⊤ →
          2 * μ * (TauCeti.compositeObj f ψ x - FStar) ≤ proxGradDominance grad_f ψ L x) := rfl

@[simp, grind =]
theorem isProxPolyakLojasiewicz_iff {μ L : ℝ} {f : H₀ → ℝ} {grad_f : H₀ → H₀} {ψ : H₀ → EReal}
    {FStar : ℝ} :
    IsProxPolyakLojasiewicz μ L f grad_f ψ FStar ↔
      0 < μ ∧ 0 < L ∧ (∀ z, ψ z ≠ ⊤ → FStar ≤ TauCeti.compositeObj f ψ z) ∧
        ∀ x, ψ x ≠ ⊤ →
          2 * μ * (TauCeti.compositeObj f ψ x - FStar) ≤ proxGradDominance grad_f ψ L x :=
  Iff.rfl

namespace IsProxPolyakLojasiewicz

variable {μ L : ℝ} {f : H₀ → ℝ} {grad_f : H₀ → H₀} {ψ : H₀ → EReal} {FStar : ℝ}

/-- Strict positivity `0 < μ` of the proximal Polyak–Łojasiewicz modulus. -/
theorem mu_pos (h : IsProxPolyakLojasiewicz μ L f grad_f ψ FStar) : 0 < μ := h.1
/-- Strict positivity `0 < L` of the smoothness parameter. -/
theorem lip_pos (h : IsProxPolyakLojasiewicz μ L f grad_f ψ FStar) : 0 < L := h.2.1
/-- Lower bound `FStar ≤ compositeObj f ψ z` on `{z | ψ z ≠ ⊤}`. -/
theorem le_compositeObj (h : IsProxPolyakLojasiewicz μ L f grad_f ψ FStar) {z : H₀}
    (hz : ψ z ≠ ⊤) : FStar ≤ TauCeti.compositeObj f ψ z := h.2.2.1 z hz
/-- Nonnegativity `0 ≤ compositeObj f ψ z - FStar` on `{z | ψ z ≠ ⊤}`. -/
theorem sub_nonneg (h : IsProxPolyakLojasiewicz μ L f grad_f ψ FStar) {z : H₀} (hz : ψ z ≠ ⊤) :
    0 ≤ TauCeti.compositeObj f ψ z - FStar := _root_.sub_nonneg.2 (h.le_compositeObj hz)
/-- Proximal-gradient dominance inequality for `ψ x ≠ ⊤`. -/
theorem two_mul_sub_le (h : IsProxPolyakLojasiewicz μ L f grad_f ψ FStar) {x : H₀} (hx : ψ x ≠ ⊤) :
    2 * μ * (TauCeti.compositeObj f ψ x - FStar) ≤ proxGradDominance grad_f ψ L x := h.2.2.2 x hx
/-- Monotonicity of `IsProxPolyakLojasiewicz` in the modulus `0 < μ' ≤ μ`. -/
theorem mono {μ' : ℝ} (h : IsProxPolyakLojasiewicz μ L f grad_f ψ FStar) (hμ' : 0 < μ')
    (hle : μ' ≤ μ) : IsProxPolyakLojasiewicz μ' L f grad_f ψ FStar :=
  ⟨hμ', h.lip_pos, fun _ hz ↦ h.le_compositeObj hz, fun _ hx ↦
    (mul_le_mul_of_nonneg_right (by linarith) (h.sub_nonneg hx)).trans (h.two_mul_sub_le hx)⟩

end IsProxPolyakLojasiewicz

/-- Equivalence between `IsProxPolyakLojasiewicz` at `ψ = 0` and
`0 < L ∧ TauCeti.IsPolyakLojasiewicz μ FStar f grad_f`. -/
theorem isProxPolyakLojasiewicz_zero_regularizer_iff {μ L : ℝ} {f : H₀ → ℝ} {grad_f : H₀ → H₀}
    {FStar : ℝ} :
    IsProxPolyakLojasiewicz μ L f grad_f 0 FStar ↔
      0 < L ∧ TauCeti.IsPolyakLojasiewicz μ FStar f grad_f := by
  rw [isProxPolyakLojasiewicz_iff, TauCeti.isPolyakLojasiewicz_iff]
  refine ⟨fun ⟨hμ, hL, hlow, hdom⟩ ↦ ⟨hL, hμ, fun x ↦ ⟨?_, ?_⟩⟩, fun ⟨hL, hμ, hpl⟩ ↦
    ⟨hμ, hL, fun z _ ↦ ?_, fun x _ ↦ ?_⟩⟩
  · simpa only [TauCeti.compositeObj_zero_right] using hlow x EReal.zero_ne_top
  · simpa only [TauCeti.compositeObj_zero_right, proxGradDominance_zero_regularizer grad_f hL x]
      using hdom x EReal.zero_ne_top
  · simpa only [TauCeti.compositeObj_zero_right] using (hpl z).1
  · simpa only [TauCeti.compositeObj_zero_right, proxGradDominance_zero_regularizer grad_f hL x]
      using (hpl x).2

end DefsAndSmoothEquiv

section Witnesses

private lemma isProper_zero_ereal {H₀ : Type*} [Zero H₀] : TauCeti.IsProper (0 : H₀ → EReal) :=
  (show (0 : H₀ → EReal) = fun _ ↦ ((0 : ℝ) : EReal) by ext; simp) ▸
    TauCeti.isProper_coe fun _ : H₀ ↦ (0 : ℝ)

private lemma convex_epigraph_zero_ereal {H₀ : Type*} [AddCommMonoid H₀] [Module ℝ H₀] :
    Convex ℝ {p : H₀ × ℝ | (0 : H₀ → EReal) p.1 ≤ p.2} :=
  (show {p : H₀ × ℝ | (0 : H₀ → EReal) p.1 ≤ p.2} = univ ×ˢ Ici (0 : ℝ) by ext ⟨_, _⟩; simp) ▸
    convex_univ.prod (convex_Ici 0)

/-- **Nonconvex smooth separation witness on `ℝ`**: `TauCeti.plNonconvexWitness` has `8`-Lipschitz
gradient `t ↦ 2 * t + 3 * Real.sin (2 * t)` and satisfies `IsProxPolyakLojasiewicz (1 / 32) 8`,
yet is neither convex nor `μ`-strongly convex for any `0 ≤ μ`. -/
theorem isProxPolyakLojasiewicz_plNonconvexWitness :
    let g : ℝ → ℝ := fun t ↦ 2 * t + 3 * Real.sin (2 * t)
    TauCeti.HasLipschitzGrad 8 TauCeti.plNonconvexWitness g ∧
      ¬ ConvexOn ℝ univ TauCeti.plNonconvexWitness ∧
      (∀ μ : ℝ, 0 ≤ μ → ¬ StrongConvexOn univ μ TauCeti.plNonconvexWitness) ∧
      IsProxPolyakLojasiewicz (1 / 32) 8 TauCeti.plNonconvexWitness g 0 0 := by
  let g : ℝ → ℝ := fun t ↦ 2 * t + 3 * Real.sin (2 * t)
  have hsmooth : TauCeti.HasLipschitzGrad 8 TauCeti.plNonconvexWitness g := by
    refine ⟨by norm_num, fun t ↦ ?_, fun s t ↦ ?_⟩
    · refine (TauCeti.hasDerivAt_plNonconvexWitness t).hasFDerivAt.congr_fderiv ?_
      ext; simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, innerSL_apply_apply,
        RCLike.inner_apply, conj_trivial, g]; ring
    · rw [Real.norm_eq_abs, Real.norm_eq_abs,
        show g s - g t = 2 * (s - t) + 3 * (Real.sin (2 * s) - Real.sin (2 * t)) by
          dsimp only [g]; ring]
      have htri := abs_add_le (2 * (s - t)) (3 * (Real.sin (2 * s) - Real.sin (2 * t)))
      have hsin := Real.abs_sin_sub_sin_le (2 * s) (2 * t)
      rw [show 2 * s - 2 * t = 2 * (s - t) by ring] at hsin
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 3)] at htri hsin; linarith
  exact ⟨hsmooth, TauCeti.not_convexOn_plNonconvexWitness,
    fun _ _ hsc ↦ TauCeti.not_convexOn_plNonconvexWitness (hsc.convexOn fun _ ↦ by positivity),
    isProxPolyakLojasiewicz_zero_regularizer_iff.2
      ⟨by norm_num, TauCeti.isPolyakLojasiewicz_plNonconvexWitness⟩⟩

/-- Non-vacuity and non-tautology witnesses for `IsProxPolyakLojasiewicz` on any
nontrivial real inner product space `H₀`. -/
theorem isProxPolyakLojasiewicz_exists_and_not_exists {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℝ H₀] [Nontrivial H₀] :
    (∃ (f : H₀ → ℝ) (grad_f : H₀ → H₀) (ψ : H₀ → EReal),
      TauCeti.IsProper ψ ∧ LowerSemicontinuous ψ ∧ Convex ℝ {p : H₀ × ℝ | ψ p.1 ≤ p.2} ∧
        IsProxPolyakLojasiewicz 1 1 f grad_f ψ 0) ∧
    (∃ (f : H₀ → ℝ) (grad_f : H₀ → H₀) (ψ : H₀ → EReal),
      TauCeti.IsProper ψ ∧ LowerSemicontinuous ψ ∧ Convex ℝ {p : H₀ × ℝ | ψ p.1 ≤ p.2} ∧
        ∀ μ L FStar : ℝ, ¬ IsProxPolyakLojasiewicz μ L f grad_f ψ FStar) := by
  obtain ⟨⟨f₁, g₁, hf₁⟩, ⟨f₂, g₂, hf₂⟩⟩ :=
    TauCeti.exists_isPolyakLojasiewicz_and_not_isPolyakLojasiewicz (E := H₀)
  exact ⟨⟨f₁, g₁, 0, isProper_zero_ereal, continuous_const.lowerSemicontinuous,
      convex_epigraph_zero_ereal, isProxPolyakLojasiewicz_zero_regularizer_iff.2 ⟨one_pos, hf₁⟩⟩,
    ⟨f₂, g₂, 0, isProper_zero_ereal, continuous_const.lowerSemicontinuous,
      convex_epigraph_zero_ereal, fun μ _ FStar h ↦
        hf₂ μ FStar (isProxPolyakLojasiewicz_zero_regularizer_iff.1 h).2⟩⟩

end Witnesses

end ProxPolyakLojasiewicz

/-! ### 3. Proof of Karimi–Nutini–Schmidt from strong convexity -/

section KarimiNutiniSchmidt

section SpectralBounds

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [Nontrivial H₀]

/-- On any nontrivial real inner product space `H₀`, `StrongConvexOn univ μ₀ f₀` and
`TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀` force `μ₀ ≤ L₀`, and when `0 < μ₀`, yield
`0 < μ₀ / L₀ ≤ 1` and `0 ≤ 1 - μ₀ / L₀ < 1`. -/
theorem le_of_strongConvexOn_hasLipschitzGrad {μ₀ L₀ : ℝ} {f₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀}
    (hf₀_sc : StrongConvexOn univ μ₀ f₀) (hf₀_sm : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀) :
    μ₀ ≤ L₀ ∧
      (0 < μ₀ → (0 < μ₀ / L₀ ∧ μ₀ / L₀ ≤ 1) ∧ (0 ≤ 1 - μ₀ / L₀ ∧ 1 - μ₀ / L₀ < 1)) := by
  have hle : μ₀ ≤ L₀ := hf₀_sc.le_of_hasLipschitzGrad hf₀_sm
  refine ⟨hle, fun hμ₀ ↦ ?_⟩
  have hL₀ : 0 < L₀ := hμ₀.trans_le hle
  exact ⟨⟨div_pos hμ₀ hL₀, (div_le_one hL₀).2 hle⟩,
    ⟨sub_nonneg.2 ((div_le_one hL₀).2 hle), sub_lt_self 1 (div_pos hμ₀ hL₀)⟩⟩

end SpectralBounds

section StrongConvexImpliesProxPL

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]

/-- **Karimi–Nutini–Schmidt theorem**: on any nontrivial complete real Hilbert space `H₀`, if
`f₀` is `μ₀`-strongly convex (`0 < μ₀`) with `L₀`-Lipschitz gradient `grad_f₀`, `ψ₀` is proper,
lower semicontinuous, and has convex epigraph, and `xStar` (`ψ₀ xStar ≠ ⊤`) minimizes
`TauCeti.compositeObj f₀ ψ₀` over `{z | ψ₀ z ≠ ⊤}`, then `f₀ + ψ₀` satisfies
`IsProxPolyakLojasiewicz μ₀ L₀ f₀ grad_f₀ ψ₀ (TauCeti.compositeObj f₀ ψ₀ xStar)`. -/
theorem isProxPolyakLojasiewicz_of_strongConvexOn [Nontrivial H₀] {μ₀ L₀ : ℝ} {f₀ : H₀ → ℝ}
    {grad_f₀ : H₀ → H₀} {ψ₀ : H₀ → EReal} {xStar : H₀} (hμ₀ : 0 < μ₀)
    (hf₀_sc : StrongConvexOn univ μ₀ f₀) (hf₀_sm : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hψ₀ : TauCeti.IsProper ψ₀) (hlsc : LowerSemicontinuous ψ₀)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2}) (hxStar_dom : ψ₀ xStar ≠ ⊤)
    (hxStar_min : ∀ z : H₀, ψ₀ z ≠ ⊤ →
      TauCeti.compositeObj f₀ ψ₀ xStar ≤ TauCeti.compositeObj f₀ ψ₀ z) :
    IsProxPolyakLojasiewicz μ₀ L₀ f₀ grad_f₀ ψ₀ (TauCeti.compositeObj f₀ ψ₀ xStar) := by
  obtain ⟨hμL, hratios⟩ := le_of_strongConvexOn_hasLipschitzGrad hf₀_sc hf₀_sm
  obtain ⟨⟨hθ_pos, _⟩, h1θ_nonneg, -⟩ := hratios hμ₀
  have hL₀ : 0 < L₀ := hμ₀.trans_le hμL
  refine ⟨hμ₀, hL₀, hxStar_min, fun x hx ↦ ?_⟩
  set θ : ℝ := μ₀ / L₀
  set w : H₀ := (1 - θ) • x + θ • xStar
  have hw_epi := TauCeti.le_coe_of_convex_epigraph hconv hx hxStar_dom h1θ_nonneg hθ_pos.le
    (sub_add_cancel 1 θ)
  have hw_top : ψ₀ w ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hw_epi
  have hw_real := EReal.toReal_le_toReal hw_epi (hψ₀.ne_bot w) (EReal.coe_ne_top _)
  rw [EReal.toReal_coe] at hw_real
  have hwx : w - x = θ • (xStar - x) := by dsimp only [w]; module
  have hsc_x := hf₀_sc.add_inner_add_half_le_of_hasFDerivAt (hf₀_sm.hasFDerivAt x) xStar
  have hw_obj : proxGradSubproblemObj grad_f₀ ψ₀ L₀ x w ≤
      -θ * (TauCeti.compositeObj f₀ ψ₀ x - TauCeti.compositeObj f₀ ψ₀ xStar) := by
    rw [proxGradSubproblemObj_def, hwx, norm_smul, Real.norm_of_nonneg hθ_pos.le, mul_pow,
      real_inner_smul_left, real_inner_comm (grad_f₀ x) (xStar - x),
      TauCeti.compositeObj_def, TauCeti.compositeObj_def]
    have hquad : L₀ / 2 * (θ ^ 2 * ‖xStar - x‖ ^ 2) = θ * (μ₀ / 2 * ‖xStar - x‖ ^ 2) := by
      dsimp only [θ]; have : L₀ ≠ 0 := hL₀.ne'; field_simp
    rw [hquad]
    linarith [mul_le_mul_of_nonneg_left (by linarith :
      ⟪grad_f₀ x, xStar - x⟫_ℝ + μ₀ / 2 * ‖xStar - x‖ ^ 2 ≤ f₀ xStar - f₀ x) hθ_pos.le]
  have hinf_le := ciInf_le (bddBelow_range_proxGradSubproblemObj grad_f₀ hψ₀ hlsc hconv hL₀ x)
    ⟨w, hw_top⟩
  rw [proxGradDominance_def]
  have hmul := mul_le_mul_of_nonpos_left (hinf_le.trans hw_obj) (by linarith : -2 * L₀ ≤ 0)
  have hlhs : -2 * L₀ * (-θ * (TauCeti.compositeObj f₀ ψ₀ x - TauCeti.compositeObj f₀ ψ₀ xStar)) =
      2 * μ₀ * (TauCeti.compositeObj f₀ ψ₀ x - TauCeti.compositeObj f₀ ψ₀ xStar) := by
    dsimp only [θ]; have : L₀ ≠ 0 := hL₀.ne'; field_simp
  rwa [hlhs] at hmul

private lemma isProxPolyakLojasiewicz_of_strongConvexOn_of_pos {μ₀ L₀ : ℝ} {f₀ : H₀ → ℝ}
    {grad_f₀ : H₀ → H₀} {ψ₀ : H₀ → EReal} {xStar : H₀} (hμ₀ : 0 < μ₀) (hL₀ : 0 < L₀)
    (hf₀_sc : StrongConvexOn univ μ₀ f₀) (hf₀_sm : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hψ₀ : TauCeti.IsProper ψ₀) (hlsc : LowerSemicontinuous ψ₀)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2}) (hxStar_dom : ψ₀ xStar ≠ ⊤)
    (hxStar_min : ∀ z : H₀, ψ₀ z ≠ ⊤ →
      TauCeti.compositeObj f₀ ψ₀ xStar ≤ TauCeti.compositeObj f₀ ψ₀ z) :
    IsProxPolyakLojasiewicz μ₀ L₀ f₀ grad_f₀ ψ₀ (TauCeti.compositeObj f₀ ψ₀ xStar) := by
  by_cases hsub : Subsingleton H₀
  · refine ⟨hμ₀, hL₀, hxStar_min, fun x hx ↦ ?_⟩
    rw [hsub.elim x xStar, sub_self, mul_zero]
    exact proxGradDominance_nonneg grad_f₀ hψ₀ hlsc hconv (x := xStar) hL₀
      (hsub.elim x xStar ▸ hx)
  · have hnontriv : Nontrivial H₀ := not_subsingleton_iff_nontrivial.1 hsub
    exact @isProxPolyakLojasiewicz_of_strongConvexOn H₀ _ _ _ hnontriv μ₀ L₀ f₀ grad_f₀ ψ₀ xStar
      hμ₀ hf₀_sc hf₀_sm hψ₀ hlsc hconv hxStar_dom hxStar_min

end StrongConvexImpliesProxPL

end KarimiNutiniSchmidt

/-! ### 4. Global linear convergence of MGProx and smooth MGOPT corollary -/

section MGProxLinearConvergence

section QuadraticGrowth

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]

private lemma half_mul_norm_sub_sq_le_compositeObj_sub {μ₀ : ℝ} {f₀ : H₀ → ℝ} {ψ₀ : H₀ → EReal}
    {xStar x : H₀} (hf₀_sc : StrongConvexOn univ μ₀ f₀) (hψ₀ : TauCeti.IsProper ψ₀)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2}) (hxStar_dom : ψ₀ xStar ≠ ⊤)
    (hxStar_min : ∀ z : H₀, ψ₀ z ≠ ⊤ →
      TauCeti.compositeObj f₀ ψ₀ xStar ≤ TauCeti.compositeObj f₀ ψ₀ z) (hx : ψ₀ x ≠ ⊤) :
    μ₀ / 2 * ‖x - xStar‖ ^ 2 ≤
      TauCeti.compositeObj f₀ ψ₀ x - TauCeti.compositeObj f₀ ψ₀ xStar := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 - t) * (μ₀ / 2 * ‖x - xStar‖ ^ 2) ≤
      TauCeti.compositeObj f₀ ψ₀ x - TauCeti.compositeObj f₀ ψ₀ xStar := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    set w := (1 - t) • xStar + t • x
    have hw_epi := TauCeti.le_coe_of_convex_epigraph hconv hxStar_dom hx
      (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hw_top : ψ₀ w ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hw_epi
    have hw_real := EReal.toReal_le_toReal hw_epi (hψ₀.ne_bot w) (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at hw_real
    have hf_w := hf₀_sc.2 (mem_univ xStar) (mem_univ x)
      (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, norm_sub_rev xStar x] at hf_w
    have hmin_w := hxStar_min w hw_top
    rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def] at hmin_w ⊢
    change f₀ w ≤ (1 - t) * f₀ xStar + t * f₀ x - (1 - t) * t * (μ₀ / 2 * ‖x - xStar‖ ^ 2) at hf_w
    exact le_of_mul_le_mul_left (a := t) (by nlinarith) ht.1
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * (μ₀ / 2 * ‖x - xStar‖ ^ 2)) (𝓝[>] 0)
      (𝓝 ((1 - 0) * (μ₀ / 2 * ‖x - xStar‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  simpa using le_of_tendsto hlim hev

end QuadraticGrowth

section CompleteRates

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {f₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀} {γ₀ : ℝ≥0} {x₀ y₀ z₀ : ℕ → H₀}

private lemma psi_x_ne_top_of_isMGProxIterSeq {ψ₀ : H₀ → EReal}
    (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀) (hψ₀ : TauCeti.IsProper ψ₀)
    (hlsc : LowerSemicontinuous ψ₀) (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2})
    (hγ₀ : 0 < γ₀) (hx0 : ψ₀ (x₀ 0) ≠ ⊤) : ∀ k : ℕ, ψ₀ (x₀ k) ≠ ⊤
  | 0 => hx0
  | k + 1 => hseq.x_succ_eq_proxGradStep k ▸
      TauCeti.apply_proxGradStep_ne_top grad_f₀ hψ₀ hlsc hconv hγ₀ (z₀ k)

/-- Per-iteration linear contraction of suboptimality along any `IsMGProxIterSeq` trajectory under
`IsProxPolyakLojasiewicz` with `(γ₀ : ℝ) = 1 / L₀`. -/
theorem IsMGProxIterSeq.compositeObj_succ_sub_le_of_proxPL {ψ₀ : H₀ → EReal} {μ₀ L₀ FStar : ℝ}
    (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀) (hψ₀ : TauCeti.IsProper ψ₀)
    (hlsc : LowerSemicontinuous ψ₀) (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2})
    (hf₀ : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hpl : IsProxPolyakLojasiewicz μ₀ L₀ f₀ grad_f₀ ψ₀ FStar)
    (hγ₀ : (γ₀ : ℝ) = 1 / L₀) {k : ℕ} (hxk : ψ₀ (x₀ k) ≠ ⊤) :
    TauCeti.compositeObj f₀ ψ₀ (x₀ (k + 1)) - FStar ≤
      (1 - μ₀ / L₀) * (TauCeti.compositeObj f₀ ψ₀ (x₀ k) - FStar) := by
  have hL₀ : 0 < L₀ := hpl.lip_pos
  have hpost := (hseq.compositeObj_chain_and_descent hψ₀ hlsc hconv hf₀ hL₀ hγ₀ hxk).2.1
  have hcoarse := hseq.compositeObj_z_le_y k
  have hpre := hseq.y_eq_proxGradStep k ▸
    proxGradDominance_compositeObj_proxGradStep_le hψ₀ hlsc hconv hf₀ hL₀ hγ₀ hxk
  have hdom := mul_le_mul_of_nonneg_left (hpl.two_mul_sub_le hxk)
    (by positivity : 0 ≤ 1 / (2 * L₀))
  have hsimp : 1 / (2 * L₀) * (2 * μ₀ * (TauCeti.compositeObj f₀ ψ₀ (x₀ k) - FStar)) =
      (μ₀ / L₀) * (TauCeti.compositeObj f₀ ψ₀ (x₀ k) - FStar) := by
    have : L₀ ≠ 0 := hL₀.ne'; field_simp
  rw [hsimp] at hdom; linarith

/-- Global linear objective suboptimality rate along any `IsMGProxIterSeq` trajectory under
`IsProxPolyakLojasiewicz` with smoothing stepsize `(γ₀ : ℝ) = 1 / L₀`. -/
theorem IsMGProxIterSeq.compositeObj_sub_le_pow_mul_of_isProxPolyakLojasiewicz {ψ₀ : H₀ → EReal}
    {μ₀ L₀ FStar : ℝ} (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀)
    (hψ₀ : TauCeti.IsProper ψ₀) (hlsc : LowerSemicontinuous ψ₀)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2}) (hf₀ : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hpl : IsProxPolyakLojasiewicz μ₀ L₀ f₀ grad_f₀ ψ₀ FStar)
    (hγ₀ : (γ₀ : ℝ) = 1 / L₀) (hx0 : ψ₀ (x₀ 0) ≠ ⊤) (k : ℕ) :
    TauCeti.compositeObj f₀ ψ₀ (x₀ k) - FStar ≤
      (1 - μ₀ / L₀) ^ k * (TauCeti.compositeObj f₀ ψ₀ (x₀ 0) - FStar) := by
  have hdom_all := psi_x_ne_top_of_isMGProxIterSeq hseq hψ₀ hlsc hconv
    (NNReal.coe_pos.1 (hγ₀ ▸ one_div_pos.2 hpl.lip_pos)) hx0
  rcases (hpl.sub_nonneg hx0).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; induction k with
    | zero => simp [← h0]
    | succ n ih =>
      simpa only [le_antisymm ih (hpl.sub_nonneg (hdom_all n)), mul_zero] using
        hseq.compositeObj_succ_sub_le_of_proxPL hψ₀ hlsc hconv hf₀ hpl hγ₀ (hdom_all n)
  · have hnonneg_rate : 0 ≤ 1 - μ₀ / L₀ := nonneg_of_mul_nonneg_left ((hpl.sub_nonneg
      (hdom_all 1)).trans (hseq.compositeObj_succ_sub_le_of_proxPL hψ₀ hlsc hconv hf₀ hpl hγ₀ hx0))
      hpos
    induction k with
    | zero => simp
    | succ n ih =>
      exact pow_succ' (1 - μ₀ / L₀) n ▸ mul_assoc (1 - μ₀ / L₀) ((1 - μ₀ / L₀) ^ n) _ ▸
        (hseq.compositeObj_succ_sub_le_of_proxPL hψ₀ hlsc hconv hf₀ hpl hγ₀ (hdom_all n)).trans
          (mul_le_mul_of_nonneg_left ih hnonneg_rate)

/-- **Global linear objective convergence of `MGProx` for strongly convex smooth-plus-nonsmooth
problems** (`0 < μ₀`, `0 < L₀`, `(γ₀ : ℝ) = 1 / L₀`). -/
theorem IsMGProxIterSeq.compositeObj_sub_le_one_sub_div_pow_mul {ψ₀ : H₀ → EReal} {μ₀ L₀ : ℝ}
    {xStar : H₀} (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀) (hψ₀ : TauCeti.IsProper ψ₀)
    (hlsc : LowerSemicontinuous ψ₀) (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2})
    (hμ₀ : 0 < μ₀) (hL₀ : 0 < L₀) (hf₀_sc : StrongConvexOn univ μ₀ f₀)
    (hf₀_sm : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀)
    (hx0 : ψ₀ (x₀ 0) ≠ ⊤) (hxStar_dom : ψ₀ xStar ≠ ⊤)
    (hxStar_min : ∀ z, ψ₀ z ≠ ⊤ → TauCeti.compositeObj f₀ ψ₀ xStar ≤ TauCeti.compositeObj f₀ ψ₀ z)
    (k : ℕ) :
    TauCeti.compositeObj f₀ ψ₀ (x₀ k) - TauCeti.compositeObj f₀ ψ₀ xStar ≤
      (1 - μ₀ / L₀) ^ k * (TauCeti.compositeObj f₀ ψ₀ (x₀ 0) - TauCeti.compositeObj f₀ ψ₀ xStar) :=
  hseq.compositeObj_sub_le_pow_mul_of_isProxPolyakLojasiewicz hψ₀ hlsc hconv hf₀_sm
    (isProxPolyakLojasiewicz_of_strongConvexOn_of_pos hμ₀ hL₀ hf₀_sc hf₀_sm hψ₀ hlsc hconv
      hxStar_dom hxStar_min) hγ₀ hx0 k

/-- Real-valued regularizer specialization (`g₀ : H₀ → ℝ`) of
`IsMGProxIterSeq.compositeObj_sub_le_one_sub_div_pow_mul`. -/
theorem IsMGProxIterSeq.add_sub_le_one_sub_div_pow_mul {g₀ : H₀ → ℝ} {μ₀ L₀ : ℝ} {xStar : H₀}
    (hseq : IsMGProxIterSeq f₀ grad_f₀ (fun z ↦ (g₀ z : EReal)) γ₀ x₀ y₀ z₀)
    (hμ₀ : 0 < μ₀) (hL₀ : 0 < L₀) (hf₀_sc : StrongConvexOn univ μ₀ f₀)
    (hf₀_sm : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀) (hg₀_conv : ConvexOn ℝ univ g₀)
    (hg₀_lsc : LowerSemicontinuous g₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀)
    (hxStar_min : IsMinOn (fun z ↦ f₀ z + g₀ z) univ xStar) (k : ℕ) :
    (f₀ (x₀ k) + g₀ (x₀ k)) - (f₀ xStar + g₀ xStar) ≤
      (1 - μ₀ / L₀) ^ k * ((f₀ (x₀ 0) + g₀ (x₀ 0)) - (f₀ xStar + g₀ xStar)) := by
  let ψ₀ : H₀ → EReal := fun z ↦ (g₀ z : EReal)
  have hψ₀_lsc := continuous_coe_real_ereal.comp_lowerSemicontinuous hg₀_lsc
    EReal.coe_strictMono.monotone
  have hψ₀_conv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2} := by
    simpa only [ψ₀, mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hg₀_conv
  have hmin : ∀ z, ψ₀ z ≠ ⊤ → TauCeti.compositeObj f₀ ψ₀ xStar ≤ TauCeti.compositeObj f₀ ψ₀ z :=
    fun z _ ↦ by simpa only [ψ₀, TauCeti.compositeObj_coe] using isMinOn_univ_iff.1 hxStar_min z
  simpa only [ψ₀, TauCeti.compositeObj_coe] using
    hseq.compositeObj_sub_le_one_sub_div_pow_mul (TauCeti.isProper_coe g₀) hψ₀_lsc hψ₀_conv
      hμ₀ hL₀ hf₀_sc hf₀_sm hγ₀ (EReal.coe_ne_top _) (EReal.coe_ne_top _) hmin k

/-- **R-linear iterate distance bound for `MGProx`**:
`‖x₀ k - xStar‖ ^ 2 ≤ 2 / μ₀ * (1 - μ₀ / L₀) ^ k * (F₀ (x₀ 0) - F₀ xStar)` for all `k : ℕ`. -/
theorem IsMGProxIterSeq.norm_sub_sq_le_one_sub_div_pow_mul {ψ₀ : H₀ → EReal} {μ₀ L₀ : ℝ}
    {xStar : H₀} (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀) (hψ₀ : TauCeti.IsProper ψ₀)
    (hlsc : LowerSemicontinuous ψ₀) (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2})
    (hμ₀ : 0 < μ₀) (hL₀ : 0 < L₀) (hf₀_sc : StrongConvexOn univ μ₀ f₀)
    (hf₀_sm : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀)
    (hx0 : ψ₀ (x₀ 0) ≠ ⊤) (hxStar_dom : ψ₀ xStar ≠ ⊤)
    (hxStar_min : ∀ z, ψ₀ z ≠ ⊤ → TauCeti.compositeObj f₀ ψ₀ xStar ≤ TauCeti.compositeObj f₀ ψ₀ z)
    (k : ℕ) :
    ‖x₀ k - xStar‖ ^ 2 ≤ 2 / μ₀ * (1 - μ₀ / L₀) ^ k *
        (TauCeti.compositeObj f₀ ψ₀ (x₀ 0) - TauCeti.compositeObj f₀ ψ₀ xStar) := by
  have hγ₀_pos : 0 < γ₀ := NNReal.coe_pos.1 (hγ₀ ▸ one_div_pos.2 hL₀)
  have hqg := half_mul_norm_sub_sq_le_compositeObj_sub hf₀_sc hψ₀ hconv hxStar_dom hxStar_min
    (psi_x_ne_top_of_isMGProxIterSeq hseq hψ₀ hlsc hconv hγ₀_pos hx0 k)
  have hrate := hseq.compositeObj_sub_le_one_sub_div_pow_mul hψ₀ hlsc hconv hμ₀ hL₀ hf₀_sc hf₀_sm
    hγ₀ hx0 hxStar_dom hxStar_min k
  have hmul := mul_le_mul_of_nonneg_left (hqg.trans hrate) (by positivity : 0 ≤ 2 / μ₀)
  have hlhs : 2 / μ₀ * (μ₀ / 2 * ‖x₀ k - xStar‖ ^ 2) = ‖x₀ k - xStar‖ ^ 2 := by
    have : μ₀ ≠ 0 := hμ₀.ne'; field_simp
  rwa [hlhs, ← mul_assoc] at hmul

/-- Asymptotic convergence `Tendsto (fun k ↦ compositeObj f₀ ψ₀ (x₀ k)) atTop (𝓝 F₀(xStar))` of
fine-grid composite objective values along any `IsMGProxIterSeq` trajectory. -/
theorem IsMGProxIterSeq.tendsto_compositeObj_atTop {ψ₀ : H₀ → EReal} {μ₀ L₀ : ℝ} {xStar : H₀}
    (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀) (hψ₀ : TauCeti.IsProper ψ₀)
    (hlsc : LowerSemicontinuous ψ₀) (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2})
    (hμ₀ : 0 < μ₀) (hL₀ : 0 < L₀) (hf₀_sc : StrongConvexOn univ μ₀ f₀)
    (hf₀_sm : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀)
    (hx0 : ψ₀ (x₀ 0) ≠ ⊤) (hxStar_dom : ψ₀ xStar ≠ ⊤)
    (hxStar_min : ∀ z, ψ₀ z ≠ ⊤ → TauCeti.compositeObj f₀ ψ₀ xStar ≤ TauCeti.compositeObj f₀ ψ₀ z) :
    Tendsto (fun k ↦ TauCeti.compositeObj f₀ ψ₀ (x₀ k)) atTop
      (𝓝 (TauCeti.compositeObj f₀ ψ₀ xStar)) := by
  by_cases hsub : Subsingleton H₀
  · exact (show (fun k ↦ TauCeti.compositeObj f₀ ψ₀ (x₀ k)) =
      fun _ ↦ TauCeti.compositeObj f₀ ψ₀ xStar by ext k; rw [hsub.elim (x₀ k) xStar]) ▸
        tendsto_const_nhds
  · have hnontriv : Nontrivial H₀ := not_subsingleton_iff_nontrivial.1 hsub
    obtain ⟨_, hratios⟩ := @le_of_strongConvexOn_hasLipschitzGrad H₀ _ _ hnontriv μ₀ L₀ f₀ grad_f₀
      hf₀_sc hf₀_sm
    obtain ⟨_, h1_nonneg, h1_lt⟩ := hratios hμ₀
    have hγ₀_pos : 0 < γ₀ := NNReal.coe_pos.1 (hγ₀ ▸ one_div_pos.2 hL₀)
    have hdom_all := psi_x_ne_top_of_isMGProxIterSeq hseq hψ₀ hlsc hconv hγ₀_pos hx0
    have hpow : Tendsto (fun k : ℕ ↦ (1 - μ₀ / L₀) ^ k *
        (TauCeti.compositeObj f₀ ψ₀ (x₀ 0) - TauCeti.compositeObj f₀ ψ₀ xStar)) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one h1_nonneg h1_lt).mul_const _
    have hdiff := squeeze_zero (fun k ↦ sub_nonneg.2 (hxStar_min (x₀ k) (hdom_all k)))
      (fun k ↦ hseq.compositeObj_sub_le_one_sub_div_pow_mul hψ₀ hlsc hconv hμ₀ hL₀ hf₀_sc hf₀_sm
        hγ₀ hx0 hxStar_dom hxStar_min k) hpow
    simpa only [zero_add, sub_add_cancel] using
      hdiff.add_const (TauCeti.compositeObj f₀ ψ₀ xStar)

/-- Strong Hilbert-norm iterate convergence `Tendsto x₀ atTop (𝓝 xStar)` to `xStar`. -/
theorem IsMGProxIterSeq.tendsto_iter_atTop {ψ₀ : H₀ → EReal} {μ₀ L₀ : ℝ} {xStar : H₀}
    (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀) (hψ₀ : TauCeti.IsProper ψ₀)
    (hlsc : LowerSemicontinuous ψ₀) (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2})
    (hμ₀ : 0 < μ₀) (hL₀ : 0 < L₀) (hf₀_sc : StrongConvexOn univ μ₀ f₀)
    (hf₀_sm : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀)
    (hx0 : ψ₀ (x₀ 0) ≠ ⊤) (hxStar_dom : ψ₀ xStar ≠ ⊤)
    (hxStar_min : ∀ z, ψ₀ z ≠ ⊤ → TauCeti.compositeObj f₀ ψ₀ xStar ≤ TauCeti.compositeObj f₀ ψ₀ z) :
    Tendsto x₀ atTop (𝓝 xStar) := by
  by_cases hsub : Subsingleton H₀
  · exact (show x₀ = fun _ ↦ xStar by ext k; exact hsub.elim (x₀ k) xStar) ▸ tendsto_const_nhds
  · have hnontriv : Nontrivial H₀ := not_subsingleton_iff_nontrivial.1 hsub
    obtain ⟨_, hratios⟩ := @le_of_strongConvexOn_hasLipschitzGrad H₀ _ _ hnontriv μ₀ L₀ f₀ grad_f₀
      hf₀_sc hf₀_sm
    obtain ⟨_, h1_nonneg, h1_lt⟩ := hratios hμ₀
    have hrhs : Tendsto (fun k : ℕ ↦ 2 / μ₀ * (1 - μ₀ / L₀) ^ k *
        (TauCeti.compositeObj f₀ ψ₀ (x₀ 0) - TauCeti.compositeObj f₀ ψ₀ xStar)) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one h1_nonneg h1_lt).const_mul (2 / μ₀)).mul_const _
    have hsq := squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun k ↦ hseq.norm_sub_sq_le_one_sub_div_pow_mul hψ₀ hlsc hconv hμ₀ hL₀ hf₀_sc hf₀_sm
        hγ₀ hx0 hxStar_dom hxStar_min k) hrhs
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact tendsto_iff_norm_sub_tendsto_zero.2
      (hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _))

end CompleteRates

end MGProxLinearConvergence

section TrajectoryHelper

variable {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]

private lemma isMGProxIterSeq_mgopt_of_grad_step {f₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀} {L₀ : ℝ}
    {x₀ y₀ z₀ : ℕ → H₀} (hL₀ : 0 < L₀)
    (hy : ∀ k, y₀ k = x₀ k - (1 / L₀) • grad_f₀ (x₀ k)) (hdesc : ∀ k, f₀ (z₀ k) ≤ f₀ (y₀ k))
    (hx : ∀ k, x₀ (k + 1) = z₀ k - (1 / L₀) • grad_f₀ (z₀ k)) :
    IsMGProxIterSeq f₀ grad_f₀ 0 (Real.toNNReal (1 / L₀)) x₀ y₀ z₀ := fun k ↦ by
  have hcoe : (Real.toNNReal (1 / L₀) : ℝ) = 1 / L₀ := Real.coe_toNNReal _ (by positivity)
  exact ⟨by rw [hy k, TauCeti.proxGradStep_zero_regularizer, hcoe], EReal.zero_ne_top,
    by simpa only [TauCeti.compositeObj_zero_right] using hdesc k,
    by rw [hx k, TauCeti.proxGradStep_zero_regularizer, hcoe]⟩

end TrajectoryHelper

section SingleSpaceMGOPT

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {f₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀} {μ₀ L₀ : ℝ} {x₀ y₀ z₀ : ℕ → H₀} {xStar : H₀}

/-- **Smooth `MGOPT` linear objective convergence (`ψ₀ = 0`)** at gradient stepsize `1 / L₀`. -/
theorem mgopt_sub_le_one_sub_div_pow_mul (hμ₀ : 0 < μ₀) (hL₀ : 0 < L₀)
    (hf₀_sc : StrongConvexOn univ μ₀ f₀) (hf₀_sm : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hxStar_min : IsMinOn f₀ univ xStar)
    (hy : ∀ k, y₀ k = x₀ k - (1 / L₀) • grad_f₀ (x₀ k)) (hdesc : ∀ k, f₀ (z₀ k) ≤ f₀ (y₀ k))
    (hx : ∀ k, x₀ (k + 1) = z₀ k - (1 / L₀) • grad_f₀ (z₀ k)) (k : ℕ) :
    f₀ (x₀ k) - f₀ xStar ≤ (1 - μ₀ / L₀) ^ k * (f₀ (x₀ 0) - f₀ xStar) := by
  simpa only [TauCeti.compositeObj_zero_right] using
    (isMGProxIterSeq_mgopt_of_grad_step hL₀ hy hdesc hx).compositeObj_sub_le_one_sub_div_pow_mul
      isProper_zero_ereal continuous_const.lowerSemicontinuous convex_epigraph_zero_ereal hμ₀ hL₀
      hf₀_sc hf₀_sm (Real.coe_toNNReal _ (by positivity)) EReal.zero_ne_top EReal.zero_ne_top
      (fun z _ ↦ by simpa only [TauCeti.compositeObj_zero_right] using
        isMinOn_univ_iff.1 hxStar_min z) k

/-- **Smooth `MGOPT` global iterate convergence (`ψ₀ = 0`)**: `Tendsto x₀ atTop (𝓝 xStar)`. -/
theorem mgopt_tendsto_iter_atTop (hμ₀ : 0 < μ₀) (hL₀ : 0 < L₀)
    (hf₀_sc : StrongConvexOn univ μ₀ f₀) (hf₀_sm : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hxStar_min : IsMinOn f₀ univ xStar)
    (hy : ∀ k, y₀ k = x₀ k - (1 / L₀) • grad_f₀ (x₀ k)) (hdesc : ∀ k, f₀ (z₀ k) ≤ f₀ (y₀ k))
    (hx : ∀ k, x₀ (k + 1) = z₀ k - (1 / L₀) • grad_f₀ (z₀ k)) :
    Tendsto x₀ atTop (𝓝 xStar) :=
  (isMGProxIterSeq_mgopt_of_grad_step hL₀ hy hdesc hx).tendsto_iter_atTop isProper_zero_ereal
    continuous_const.lowerSemicontinuous convex_epigraph_zero_ereal hμ₀ hL₀ hf₀_sc hf₀_sm
    (Real.coe_toNNReal _ (by positivity)) EReal.zero_ne_top EReal.zero_ne_top fun z _ ↦ by
      simpa only [TauCeti.compositeObj_zero_right] using isMinOn_univ_iff.1 hxStar_min z

end SingleSpaceMGOPT

end Papers.arxiv_2302_04077

end

end
