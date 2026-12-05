module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger R Dullin, "The Lagrange top and the
   fifth Painlev\'e equation", arXiv:2310.05533 (v1), https://arxiv.org/abs/2310.05533v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Fifth Painlevé Equation: Modified, Hyperbolic, and Trigonometric Forms

Formalizes Sections 1–2 and the discrete symmetry and seed-solution results from Section 4 of
Holger R. Dullin, *"The Lagrange top and the fifth Painlevé equation"* (`arXiv:2310.05533v1`),
under standard Lean axioms.

## Main declarations

- **Standard & modified $P_V$ (`eqn:PVw`)**: `painleveVRHS`, `IsPainleveVOn`,
  `modifiedPainleveVRHS`, `IsModifiedPainleveVOn`, `_def`/`_iff` APIs, accessors, and log/exp
  equivalences (`isPainleveVOn_iff_isModifiedPainleveVOn`,
  `isModifiedPainleveVOn_iff_isPainleveVOn`, `isModifiedPainleveVOn_log_iff_isPainleveVOn`).
- **Hyperbolic & trigonometric $P_V$ (`eqn:trigform`)**: `V_hyp`, `V_hyp_deriv`,
  `hasDerivAt_V_hyp`, `IsHyperbolicPainleveVOn`, `V_trig`, `V_trig_deriv`, `hasDerivAt_V_trig`,
  `IsTrigPainleveVOn`, `isModifiedPainleveVOn_coth_sq_iff_isHyperbolicPainleveVOn`,
  `isModifiedPainleveVOn_neg_cot_sq_iff_isTrigPainleveVOn`.
- **Complex forms & $y \mapsto i y$**: `modifiedPainleveVComplexRHS`,
  `IsModifiedPainleveVComplexOn`, `V_hypComplex`, `V_hypComplex_deriv`,
  `IsHyperbolicPainleveVComplexOn`, `V_trigComplex`, `V_trigComplex_deriv`,
  `IsTrigPainleveVComplexOn`, `isTrigPainleveVComplexOn_iff_isHyperbolicPainleveVComplexOn`,
  and complex $\coth^2$/$-\cot^2$ equivalences.
- **Discrete symmetry, seeds, limits & witnesses**: `isPainleveVOn_inv_iff`,
  `isModifiedPainleveVOn_inv_iff`, `isTrigPainleveVOn_pi_sub_iff`,
  `isPainleveVOn_const_neg_one_iff`, `isModifiedPainleveVOn_const_neg_one_iff`,
  `isTrigPainleveVOn_const_pi_div_two_iff`, `tendsto_cot_sq_atTop`, `tendsto_neg_cot_sq_atBot`,
  `tendsto_neg_cot_sq_pi`, `tendsto_coth_sq_atTop`, `tendsto_coth_sq_one`, and constant/free
  real and complex witnesses.

## Source correspondence

`PainleveLagrange.tex` (`arXiv:2310.05533v1`): Section 1
(`\label{eqn:PVw}`, lines 71–78), Section 2 (lines 106–142), and Section 4 (lines 255–263).

## Formalization Notes

None for the sections formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2310_05533

open Filter Set
open scoped Topology

/-! ### 1. Standard and Modified Fifth Painlevé Equations on `ℝ` -/

/-- Right-hand side of the fifth Painlevé ODE $P_V$ in the standard variable $w(\zeta)$. -/
noncomputable def painleveVRHS (α β γ δ ζ w w' : ℝ) : ℝ :=
  (1 / (2 * w) + 1 / (w - 1)) * w' ^ 2 - (1 / ζ) * w' +
    ((w - 1) ^ 2 / ζ ^ 2) * (α * w + β / w) + γ * w / ζ + δ * w * (w + 1) / (w - 1)

/-- Definitional unfolding of `painleveVRHS`. -/
lemma painleveVRHS_def (α β γ δ ζ w w' : ℝ) : painleveVRHS α β γ δ ζ w w' =
    (1 / (2 * w) + 1 / (w - 1)) * w' ^ 2 - (1 / ζ) * w' +
      ((w - 1) ^ 2 / ζ ^ 2) * (α * w + β / w) + γ * w / ζ + δ * w * (w + 1) / (w - 1) := rfl

/-- Predicate asserting that `w : ℝ → ℝ` is a classical $C^2$ solution of $P_V$ on an open set
`s ⊆ ℝ` avoiding `ζ = 0`, `w = 0`, and `w = 1`. -/
def IsPainleveVOn (α β γ δ : ℝ) (w : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ ContDiffOn ℝ 2 w s ∧ (∀ ζ ∈ s, ζ ≠ 0 ∧ w ζ ≠ 0 ∧ w ζ ≠ 1) ∧
    ∀ ζ ∈ s, deriv (deriv w) ζ = painleveVRHS α β γ δ ζ (w ζ) (deriv w ζ)

/-- Definitional unfolding of `IsPainleveVOn`. -/
lemma isPainleveVOn_def (α β γ δ : ℝ) (w : ℝ → ℝ) (s : Set ℝ) : IsPainleveVOn α β γ δ w s =
    (IsOpen s ∧ ContDiffOn ℝ 2 w s ∧ (∀ ζ ∈ s, ζ ≠ 0 ∧ w ζ ≠ 0 ∧ w ζ ≠ 1) ∧
      ∀ ζ ∈ s, deriv (deriv w) ζ = painleveVRHS α β γ δ ζ (w ζ) (deriv w ζ)) := rfl

section
variable {α β γ δ : ℝ} {w w₁ w₂ : ℝ → ℝ} {s t : Set ℝ}

/-- Characterization of `IsPainleveVOn`. -/
@[simp, grind =]
lemma isPainleveVOn_iff : IsPainleveVOn α β γ δ w s ↔
    IsOpen s ∧ ContDiffOn ℝ 2 w s ∧ (∀ ζ ∈ s, ζ ≠ 0 ∧ w ζ ≠ 0 ∧ w ζ ≠ 1) ∧
      ∀ ζ ∈ s, deriv (deriv w) ζ = painleveVRHS α β γ δ ζ (w ζ) (deriv w ζ) := Iff.rfl
/-- Openness of the domain of a local $P_V$ solution. -/
theorem IsPainleveVOn.isOpen (hw : IsPainleveVOn α β γ δ w s) : IsOpen s := hw.1
/-- $C^2$ regularity of a local $P_V$ solution on `s`. -/
theorem IsPainleveVOn.contDiffOn (hw : IsPainleveVOn α β γ δ w s) : ContDiffOn ℝ 2 w s := hw.2.1
/-- Points in the domain of a local $P_V$ solution are nonzero. -/
theorem IsPainleveVOn.ne_zero (hw : IsPainleveVOn α β γ δ w s) {ζ : ℝ} (hζ : ζ ∈ s) :
    ζ ≠ 0 := (hw.2.2.1 ζ hζ).1
/-- Values of a local $P_V$ solution on `s` avoid `0`. -/
theorem IsPainleveVOn.val_ne_zero (hw : IsPainleveVOn α β γ δ w s) {ζ : ℝ} (hζ : ζ ∈ s) :
    w ζ ≠ 0 := (hw.2.2.1 ζ hζ).2.1
/-- Values of a local $P_V$ solution on `s` avoid `1`. -/
theorem IsPainleveVOn.val_ne_one (hw : IsPainleveVOn α β γ δ w s) {ζ : ℝ} (hζ : ζ ∈ s) :
    w ζ ≠ 1 := (hw.2.2.1 ζ hζ).2.2
/-- Pointwise second-order differential identity for a local $P_V$ solution. -/
theorem IsPainleveVOn.deriv_deriv_eq (hw : IsPainleveVOn α β γ δ w s) {ζ : ℝ} (hζ : ζ ∈ s) :
    deriv (deriv w) ζ = painleveVRHS α β γ δ ζ (w ζ) (deriv w ζ) := hw.2.2.2 ζ hζ
/-- Restriction of a local $P_V$ solution to an open subset. -/
theorem IsPainleveVOn.mono (hw : IsPainleveVOn α β γ δ w t) (hst : s ⊆ t) (hs : IsOpen s) :
    IsPainleveVOn α β γ δ w s :=
  ⟨hs, hw.contDiffOn.mono hst, fun _ hζ ↦ hw.2.2.1 _ (hst hζ),
    fun _ hζ ↦ hw.deriv_deriv_eq (hst hζ)⟩
/-- Congruence of `IsPainleveVOn` under pointwise equality on `s`. -/
theorem IsPainleveVOn.congr (hw : IsPainleveVOn α β γ δ w₁ s) (heq : EqOn w₁ w₂ s) :
    IsPainleveVOn α β γ δ w₂ s := by
  refine ⟨hw.isOpen, hw.contDiffOn.congr heq.symm, fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_⟩
  · rw [← heq hζ]; exact hw.2.2.1 ζ hζ
  · have hnhds : w₁ =ᶠ[𝓝 ζ] w₂ := eventuallyEq_of_mem (hw.isOpen.mem_nhds hζ) heq
    rw [← hnhds.deriv.deriv_eq, ← hnhds.deriv_eq, ← heq hζ]; exact hw.deriv_deriv_eq hζ
end

/-- Right-hand side of the modified fifth Painlevé ODE in logarithmic time $\tau = \log \zeta$,
with parameters $\kappa_\infty^2 = 2 \alpha$ (`kInfSq`) and $\kappa_0^2 = -2 \beta$ (`kZeroSq`). -/
noncomputable def modifiedPainleveVRHS (kInfSq kZeroSq γ δ τ w w' : ℝ) : ℝ :=
  (1 / (2 * w) + 1 / (w - 1)) * w' ^ 2 +
    (1 / 2 : ℝ) * (w - 1) ^ 2 * (kInfSq * w - kZeroSq / w) +
    γ * Real.exp τ * w + δ * Real.exp (2 * τ) * w * (w + 1) / (w - 1)

/-- Definitional unfolding of `modifiedPainleveVRHS`. -/
lemma modifiedPainleveVRHS_def (kInfSq kZeroSq γ δ τ w w' : ℝ) :
    modifiedPainleveVRHS kInfSq kZeroSq γ δ τ w w' =
      (1 / (2 * w) + 1 / (w - 1)) * w' ^ 2 +
        (1 / 2 : ℝ) * (w - 1) ^ 2 * (kInfSq * w - kZeroSq / w) +
        γ * Real.exp τ * w + δ * Real.exp (2 * τ) * w * (w + 1) / (w - 1) := rfl

/-- Predicate asserting that `w : ℝ → ℝ` is a classical $C^2$ solution of modified $P_V$ on an
open set `s ⊆ ℝ` avoiding `w = 0` and `w = 1`. -/
def IsModifiedPainleveVOn (kInfSq kZeroSq γ δ : ℝ) (w : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ ContDiffOn ℝ 2 w s ∧ (∀ τ ∈ s, w τ ≠ 0 ∧ w τ ≠ 1) ∧
    ∀ τ ∈ s, deriv (deriv w) τ = modifiedPainleveVRHS kInfSq kZeroSq γ δ τ (w τ) (deriv w τ)

/-- Definitional unfolding of `IsModifiedPainleveVOn`. -/
lemma isModifiedPainleveVOn_def (kInfSq kZeroSq γ δ : ℝ) (w : ℝ → ℝ) (s : Set ℝ) :
    IsModifiedPainleveVOn kInfSq kZeroSq γ δ w s = (IsOpen s ∧ ContDiffOn ℝ 2 w s ∧
      (∀ τ ∈ s, w τ ≠ 0 ∧ w τ ≠ 1) ∧
      ∀ τ ∈ s, deriv (deriv w) τ = modifiedPainleveVRHS kInfSq kZeroSq γ δ τ (w τ) (deriv w τ)) :=
  rfl

section
variable {kInfSq kZeroSq γ δ : ℝ} {w w₁ w₂ : ℝ → ℝ} {s t : Set ℝ}

/-- Characterization of `IsModifiedPainleveVOn`. -/
@[simp, grind =]
lemma isModifiedPainleveVOn_iff : IsModifiedPainleveVOn kInfSq kZeroSq γ δ w s ↔
    IsOpen s ∧ ContDiffOn ℝ 2 w s ∧ (∀ τ ∈ s, w τ ≠ 0 ∧ w τ ≠ 1) ∧
      ∀ τ ∈ s, deriv (deriv w) τ = modifiedPainleveVRHS kInfSq kZeroSq γ δ τ (w τ) (deriv w τ) :=
  Iff.rfl
/-- Openness of the domain of a local modified $P_V$ solution. -/
theorem IsModifiedPainleveVOn.isOpen (hw : IsModifiedPainleveVOn kInfSq kZeroSq γ δ w s) :
    IsOpen s := hw.1
/-- $C^2$ regularity of a local modified $P_V$ solution on `s`. -/
theorem IsModifiedPainleveVOn.contDiffOn (hw : IsModifiedPainleveVOn kInfSq kZeroSq γ δ w s) :
    ContDiffOn ℝ 2 w s := hw.2.1
/-- Values of a local modified $P_V$ solution on `s` avoid `0`. -/
theorem IsModifiedPainleveVOn.val_ne_zero (hw : IsModifiedPainleveVOn kInfSq kZeroSq γ δ w s)
    {τ : ℝ} (hτ : τ ∈ s) : w τ ≠ 0 := (hw.2.2.1 τ hτ).1
/-- Values of a local modified $P_V$ solution on `s` avoid `1`. -/
theorem IsModifiedPainleveVOn.val_ne_one (hw : IsModifiedPainleveVOn kInfSq kZeroSq γ δ w s)
    {τ : ℝ} (hτ : τ ∈ s) : w τ ≠ 1 := (hw.2.2.1 τ hτ).2
/-- Pointwise second-order differential identity for a local modified $P_V$ solution. -/
theorem IsModifiedPainleveVOn.deriv_deriv_eq (hw : IsModifiedPainleveVOn kInfSq kZeroSq γ δ w s)
    {τ : ℝ} (hτ : τ ∈ s) :
    deriv (deriv w) τ = modifiedPainleveVRHS kInfSq kZeroSq γ δ τ (w τ) (deriv w τ) :=
  hw.2.2.2 τ hτ
/-- Restriction of a local modified $P_V$ solution to an open subset. -/
theorem IsModifiedPainleveVOn.mono (hw : IsModifiedPainleveVOn kInfSq kZeroSq γ δ w t)
    (hst : s ⊆ t) (hs : IsOpen s) : IsModifiedPainleveVOn kInfSq kZeroSq γ δ w s :=
  ⟨hs, hw.contDiffOn.mono hst, fun _ hτ ↦ hw.2.2.1 _ (hst hτ),
    fun _ hτ ↦ hw.deriv_deriv_eq (hst hτ)⟩
/-- Congruence of `IsModifiedPainleveVOn` under pointwise equality on `s`. -/
theorem IsModifiedPainleveVOn.congr (hw : IsModifiedPainleveVOn kInfSq kZeroSq γ δ w₁ s)
    (heq : EqOn w₁ w₂ s) : IsModifiedPainleveVOn kInfSq kZeroSq γ δ w₂ s := by
  refine ⟨hw.isOpen, hw.contDiffOn.congr heq.symm, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · rw [← heq hτ]; exact hw.2.2.1 τ hτ
  · have hnhds : w₁ =ᶠ[𝓝 τ] w₂ := eventuallyEq_of_mem (hw.isOpen.mem_nhds hτ) heq
    rw [← hnhds.deriv.deriv_eq, ← hnhds.deriv_eq, ← heq hτ]; exact hw.deriv_deriv_eq hτ
end

private lemma log_image_eq_preimage_exp {s : Set ℝ} (hs_pos : s ⊆ Set.Ioi 0) :
    Real.log '' s = Real.exp ⁻¹' s := by
  ext τ; constructor
  · rintro ⟨ζ, hζ, rfl⟩; change Real.exp (Real.log ζ) ∈ s; rwa [Real.exp_log (hs_pos hζ)]
  · intro hτ; exact ⟨Real.exp τ, hτ, Real.log_exp τ⟩

private lemma isOpen_log_image_iff {s : Set ℝ} (hs_pos : s ⊆ Set.Ioi 0) :
    IsOpen (Real.log '' s) ↔ IsOpen s := by
  constructor
  · intro hu
    have hs_eq : s = Set.Ioi 0 ∩ Real.log ⁻¹' (Real.log '' s) := by
      ext ζ; exact ⟨fun hζ ↦ ⟨hs_pos hζ, mem_image_of_mem _ hζ⟩,
        fun ⟨hζ, ⟨ξ, hξ, hlog⟩⟩ ↦ (Real.log_injOn_pos hζ (hs_pos hξ) hlog.symm) ▸ hξ⟩
    rw [hs_eq]
    exact isOpen_iff_mem_nhds.mpr fun ζ ⟨hζ_pos, hζ_log⟩ ↦ inter_mem (isOpen_Ioi.mem_nhds hζ_pos)
      ((Real.continuousAt_log hζ_pos.ne').preimage_mem_nhds (hu.mem_nhds hζ_log))
  · intro hs; rw [log_image_eq_preimage_exp hs_pos]; exact hs.preimage Real.continuous_exp

private lemma painleveVRHS_eq_exp_sub {α β γ δ τ w w' : ℝ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    Real.exp (2 * τ) * painleveVRHS α β γ δ (Real.exp τ) w ((Real.exp τ)⁻¹ * w') + w' =
      modifiedPainleveVRHS (2 * α) (-2 * β) γ δ τ w w' := by
  have hexp := Real.exp_ne_zero τ
  have hexp2 : Real.exp (2 * τ) = Real.exp τ ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hw1_sub : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  rw [painleveVRHS_def, modifiedPainleveVRHS_def, hexp2]; field_simp; ring

/-- **Reparameterization equivalence between standard $P_V$ and modified $P_V$:** for any subset
`s ⊆ (0, ∞)`, `w` solves $P_V(\alpha, \beta, \gamma, \delta)$ on `s` if and only if
$\tau \mapsto w(e^\tau)$ solves the modified $P_V$ equation with parameters
$(2\alpha, -2\beta, \gamma, \delta)$ on $\log(s)$. -/
theorem isPainleveVOn_iff_isModifiedPainleveVOn {α β γ δ : ℝ} {w : ℝ → ℝ} {s : Set ℝ}
    (hs_pos : s ⊆ Set.Ioi 0) :
    IsPainleveVOn α β γ δ w s ↔
      IsModifiedPainleveVOn (2 * α) (-2 * β) γ δ (fun τ ↦ w (Real.exp τ)) (Real.log '' s) := by
  have hu_eq := log_image_eq_preimage_exp hs_pos
  have mem_s : ∀ {t : ℝ}, t ∈ Real.log '' s → Real.exp t ∈ s := fun ht ↦ by
    rw [hu_eq] at ht; exact ht
  constructor
  · intro hw; have hu_open := (isOpen_log_image_iff hs_pos).mpr hw.isOpen
    refine ⟨hu_open, hw.contDiffOn.comp Real.contDiff_exp.contDiffOn (fun _ ht ↦ mem_s ht),
      fun _ ht ↦ ⟨hw.val_ne_zero (mem_s ht), hw.val_ne_one (mem_s ht)⟩, fun τ hτ ↦ ?_⟩
    have hζ := mem_s hτ
    have hder1 : ∀ t ∈ Real.log '' s,
        HasDerivAt (fun x ↦ w (Real.exp x)) (Real.exp t * deriv w (Real.exp t)) t := fun t ht ↦
      (((hw.contDiffOn.contDiffAt (hw.isOpen.mem_nhds (mem_s ht))).differentiableAt
        (by norm_num)).hasDerivAt.comp t (Real.hasDerivAt_exp t)).congr_deriv (by ring)
    have hwd_d := ((hw.contDiffOn.deriv_of_isOpen hw.isOpen (by norm_num)).contDiffAt
      (hw.isOpen.mem_nhds hζ)).differentiableAt one_ne_zero
    have hder2 := ((Real.hasDerivAt_exp τ).fun_mul
      (hwd_d.hasDerivAt.comp τ (Real.hasDerivAt_exp τ))).congr_of_eventuallyEq
      (eventuallyEq_of_mem (hu_open.mem_nhds hτ) fun t ht ↦ (hder1 t ht).deriv)
    have hdv := (hder1 τ hτ).deriv
    have hd2v : deriv (deriv (fun x ↦ w (Real.exp x))) τ =
        Real.exp τ ^ 2 * deriv (deriv w) (Real.exp τ) + deriv (fun x ↦ w (Real.exp x)) τ := by
      rw [hder2.deriv, hdv]; dsimp only [Function.comp_apply]; ring
    rw [hd2v, hw.deriv_deriv_eq hζ,
      show deriv w (Real.exp τ) = (Real.exp τ)⁻¹ * deriv (fun x ↦ w (Real.exp x)) τ by
        rw [hdv, inv_mul_cancel_left₀ (Real.exp_ne_zero τ)],
      show Real.exp τ ^ 2 = Real.exp (2 * τ) by rw [two_mul, Real.exp_add, sq]]
    exact painleveVRHS_eq_exp_sub (hw.val_ne_zero hζ) (hw.val_ne_one hζ)
  · intro hv; have hs_open := (isOpen_log_image_iff hs_pos).mp hv.isOpen
    have hw_eqOn : EqOn (fun ζ ↦ w (Real.exp (Real.log ζ))) w s := fun ζ hζ ↦ by
      dsimp only; rw [Real.exp_log (hs_pos hζ)]
    have hw_ne : ∀ ζ ∈ s, ζ ≠ 0 ∧ w ζ ≠ 0 ∧ w ζ ≠ 1 := fun ζ hζ ↦ by
      have hne := hv.2.2.1 (Real.log ζ) (mem_image_of_mem Real.log hζ)
      dsimp only at hne; rw [Real.exp_log (hs_pos hζ)] at hne; exact ⟨(hs_pos hζ).ne', hne⟩
    refine ⟨hs_open, (hv.contDiffOn.comp (Real.contDiffOn_log.mono fun ζ hζ ↦ (hs_pos hζ).ne')
      (fun ζ hζ ↦ mem_image_of_mem Real.log hζ)).congr hw_eqOn.symm, hw_ne, fun ζ hζ ↦ ?_⟩
    have hζ_pos := hs_pos hζ; have hζ0 : ζ ≠ 0 := hζ_pos.ne'
    have hlog_mem := mem_image_of_mem Real.log hζ
    have hder1 : ∀ ξ ∈ s,
        HasDerivAt w (ξ⁻¹ * deriv (fun x ↦ w (Real.exp x)) (Real.log ξ)) ξ := fun ξ hξ ↦
      ((((hv.contDiffOn.contDiffAt (hv.isOpen.mem_nhds
        (mem_image_of_mem Real.log hξ))).differentiableAt (by norm_num)).hasDerivAt.comp ξ
        (Real.hasDerivAt_log (hs_pos hξ).ne')).congr_of_eventuallyEq
        (eventuallyEq_of_mem (hs_open.mem_nhds hξ) fun _ hx ↦ (hw_eqOn hx).symm)).congr_deriv
        (by ring)
    have hvd_d := ((hv.contDiffOn.deriv_of_isOpen hv.isOpen (by norm_num)).contDiffAt
      (hv.isOpen.mem_nhds hlog_mem)).differentiableAt one_ne_zero
    have hder2 := ((hasDerivAt_inv hζ0).fun_mul
      (hvd_d.hasDerivAt.comp ζ (Real.hasDerivAt_log hζ0))).congr_of_eventuallyEq
      (eventuallyEq_of_mem (hs_open.mem_nhds hζ) fun ξ hξ ↦ (hder1 ξ hξ).deriv)
    have hd2w : deriv (deriv w) ζ = (deriv (deriv (fun x ↦ w (Real.exp x))) (Real.log ζ) -
        deriv (fun x ↦ w (Real.exp x)) (Real.log ζ)) / ζ ^ 2 := by
      rw [hder2.deriv]; dsimp only [Function.comp_apply]; field_simp; ring
    have h_alg := painleveVRHS_eq_exp_sub (α := α) (β := β) (γ := γ) (δ := δ)
      (τ := Real.log ζ) (w := w ζ) (w' := deriv (fun x ↦ w (Real.exp x)) (Real.log ζ))
      (hw_ne ζ hζ).2.1 (hw_ne ζ hζ).2.2
    rw [Real.exp_log hζ_pos, ← (hder1 ζ hζ).deriv] at h_alg
    have hv_ode := hv.deriv_deriv_eq hlog_mem; rw [Real.exp_log hζ_pos, ← h_alg] at hv_ode
    rw [hd2w, hv_ode, show Real.exp (2 * Real.log ζ) = ζ ^ 2 by
      rw [two_mul, Real.exp_add, Real.exp_log hζ_pos, sq]]
    field_simp; ring

/-- Inverse reparameterization between modified $P_V$ on `s` and standard $P_V$ on `Real.exp '' s`,
sending $w(\tau) \mapsto w(\log \zeta)$. -/
theorem isModifiedPainleveVOn_iff_isPainleveVOn {kInfSq kZeroSq γ δ : ℝ} {w : ℝ → ℝ}
    {s : Set ℝ} :
    IsModifiedPainleveVOn kInfSq kZeroSq γ δ w s ↔
      IsPainleveVOn (kInfSq / 2) (-kZeroSq / 2) γ δ (fun ζ ↦ w (Real.log ζ)) (Real.exp '' s) := by
  have himg_pos : Real.exp '' s ⊆ Set.Ioi 0 := by rintro _ ⟨τ, _, rfl⟩; exact Real.exp_pos τ
  have hlog_img : Real.log '' (Real.exp '' s) = s := by
    ext τ; exact ⟨by rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; rwa [Real.log_exp],
      fun hτ ↦ ⟨Real.exp τ, mem_image_of_mem _ hτ, Real.log_exp τ⟩⟩
  rw [isPainleveVOn_iff_isModifiedPainleveVOn himg_pos, hlog_img,
    show 2 * (kInfSq / 2) = kInfSq by ring, show -2 * (-kZeroSq / 2) = kZeroSq by ring]
  exact ⟨fun h ↦ h.congr (fun τ _ ↦ congrArg w (Real.log_exp τ).symm),
    fun h ↦ h.congr (fun τ _ ↦ congrArg w (Real.log_exp τ))⟩

/-- Reparameterization from modified $P_V$ on $\log(s)$ back to standard $P_V$ on `s ⊆ (0, ∞)` via
$\zeta \mapsto w(\log \zeta)$. -/
theorem isModifiedPainleveVOn_log_iff_isPainleveVOn {α β γ δ : ℝ} {w : ℝ → ℝ} {s : Set ℝ}
    (hs_pos : s ⊆ Set.Ioi 0) :
    IsModifiedPainleveVOn (2 * α) (-2 * β) γ δ w (Real.log '' s) ↔
      IsPainleveVOn α β γ δ (fun ζ ↦ w (Real.log ζ)) s := by
  have hexp_img : Real.exp '' (Real.log '' s) = s := by
    ext ζ; exact ⟨by rintro ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩; rwa [Real.exp_log (hs_pos hξ)],
      fun hζ ↦ ⟨Real.log ζ, mem_image_of_mem _ hζ, Real.exp_log (hs_pos hζ)⟩⟩
  rw [isModifiedPainleveVOn_iff_isPainleveVOn, hexp_img,
    show 2 * α / 2 = α by ring, show -(-2 * β) / 2 = β by ring]

/-! ### 2. Shared Helpers and Real Hyperbolic / Trigonometric Forms -/

private lemma contDiffOn_of_continuousOn_comp {𝕜 : Type*} [RCLike 𝕜]
    {φ y : 𝕜 → 𝕜} {s : Set 𝕜} (hs : IsOpen s) (hy_cont : ContinuousOn y s)
    (hcomp : ContDiffOn 𝕜 2 (fun τ ↦ φ (y τ)) s)
    (hφ : ∀ τ ∈ s, ContDiffAt 𝕜 2 φ (y τ) ∧ ∃ d : 𝕜, HasDerivAt φ d (y τ) ∧ d ≠ 0) :
    ContDiffOn 𝕜 2 y s := by
  intro τ₀ hτ₀; obtain ⟨hφ_cd, d, hd_deriv, hd_ne⟩ := hφ τ₀ hτ₀
  have h_fderiv := hd_deriv.hasFDerivAt_equiv hd_ne
  let g : 𝕜 → 𝕜 := hφ_cd.localInverse h_fderiv (by norm_num)
  have h_ev : (fun τ ↦ g (φ (y τ))) =ᶠ[𝓝 τ₀] y :=
    (hy_cont.continuousAt (hs.mem_nhds hτ₀)).tendsto.eventually
      (hφ_cd.hasStrictFDerivAt h_fderiv (by norm_num)).eventually_left_inverse
  exact (((hφ_cd.to_localInverse h_fderiv (by norm_num)).comp τ₀
    (hcomp.contDiffAt (hs.mem_nhds hτ₀))).congr_of_eventuallyEq h_ev.symm).contDiffWithinAt

private lemma hasDerivAt_V_template {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {f g h : 𝕜 → 𝕜} {y f' g' h' a b c d : 𝕜} (hf : HasDerivAt f f' y)
    (hg : HasDerivAt g g' y) (hh : HasDerivAt h h' y) (hf0 : f y ≠ 0) (hg0 : g y ≠ 0) :
    HasDerivAt (fun z ↦ a / (2 * f z ^ 2) + b / (2 * g z ^ 2) + c * h z + d * h z ^ 2)
      (-(a * f' / f y ^ 3) - b * g' / g y ^ 3 + c * h' + 2 * d * h y * h') y := by
  have hd1 : HasDerivAt (fun z ↦ a / (2 * f z ^ 2)) (-(a * f' / f y ^ 3)) y := by
    convert (hasDerivAt_const y a).fun_div ((hf.fun_pow 2).const_mul 2)
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hf0)) using 1
    generalize f y = S at hf0 ⊢; norm_num; field_simp
  have hd2 : HasDerivAt (fun z ↦ b / (2 * g z ^ 2)) (-(b * g' / g y ^ 3)) y := by
    convert (hasDerivAt_const y b).fun_div ((hg.fun_pow 2).const_mul 2)
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hg0)) using 1
    generalize g y = C at hg0 ⊢; norm_num; field_simp
  convert ((hd1.fun_add hd2).fun_add (hh.const_mul c)).fun_add ((hh.fun_pow 2).const_mul d)
    using 1
  norm_num; ring

private lemma alg_coth_sq_ode {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {kInfSq kZeroSq γ δ E E2 S C y' y'' : 𝕜} (hS : S ≠ 0) (hC : C ≠ 0) (h1 : C ^ 2 - S ^ 2 = 1) :
    let w := (C / S) ^ 2; let w' := (-C / S ^ 3) * y'
    (-C / S ^ 3) * y'' + (3 * C ^ 2 - S ^ 2) / (2 * S ^ 4) * y' ^ 2 -
        ((1 / (2 * w) + 1 / (w - 1)) * w' ^ 2 +
          (1 / 2 : 𝕜) * (w - 1) ^ 2 * (kInfSq * w - kZeroSq / w) +
          γ * E * w + δ * E2 * w * (w + 1) / (w - 1)) =
      (-C / S ^ 3) * (y'' + (kInfSq * C / (2 * S ^ 3) - kZeroSq * S / (2 * C ^ 3) +
        (γ * E / 2) * (2 * S * C) + (δ * E2 / 2) * (C ^ 2 + S ^ 2) * (2 * S * C))) := by
  dsimp only; have hw1 : (C / S) ^ 2 - 1 = 1 / S ^ 2 := by field_simp; linear_combination h1
  rw [hw1]; have hC2 : C ^ 2 = S ^ 2 + 1 := by linear_combination h1
  field_simp; rw [← sub_eq_zero]
  rw [show C ^ 4 = (C ^ 2) ^ 2 by ring, show C ^ 3 = C * C ^ 2 by ring, hC2]; ring

private lemma alg_neg_cot_sq_ode {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {kInfSq kZeroSq γ δ E E2 s c y' y'' : 𝕜} (hs : s ≠ 0) (hc : c ≠ 0) (h1 : s ^ 2 + c ^ 2 = 1) :
    let w := -(c / s) ^ 2; let w' := (c / s ^ 3) * y'
    (c / s ^ 3) * y'' - (s ^ 2 + 3 * c ^ 2) / (2 * s ^ 4) * y' ^ 2 -
        ((1 / (2 * w) + 1 / (w - 1)) * w' ^ 2 +
          (1 / 2 : 𝕜) * (w - 1) ^ 2 * (kInfSq * w - kZeroSq / w) +
          γ * E * w + δ * E2 * w * (w + 1) / (w - 1)) =
      (c / s ^ 3) * (y'' + (kInfSq * c / (2 * s ^ 3) - kZeroSq * s / (2 * c ^ 3) +
        (γ * E / 2) * (2 * s * c) + (δ * E2 / 2) * (c ^ 2 - s ^ 2) * (2 * s * c))) := by
  dsimp only; have hw1 : -(c / s) ^ 2 - 1 = -1 / s ^ 2 := by field_simp; linear_combination -h1
  rw [hw1]; have hc2 : c ^ 2 = 1 - s ^ 2 := by linear_combination h1
  field_simp; rw [← sub_eq_zero]
  rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, show c ^ 3 = c * c ^ 2 by ring, hc2]; ring

private lemma coth_sq_ne_zero_and_ne_one {𝕜 : Type*} [Field 𝕜] {S C : 𝕜}
    (hS : S ≠ 0) (hC : C ≠ 0) (h1 : C ^ 2 - S ^ 2 = 1) :
    (C / S) ^ 2 ≠ 0 ∧ (C / S) ^ 2 ≠ 1 := by
  refine ⟨pow_ne_zero 2 (div_ne_zero hC hS), fun heq ↦ ?_⟩
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hS)] at heq
  rw [heq, sub_self] at h1; exact zero_ne_one h1

private lemma neg_cot_sq_ne_zero_and_ne_one {𝕜 : Type*} [Field 𝕜] {s c : 𝕜}
    (hs : s ≠ 0) (hc : c ≠ 0) (h1 : s ^ 2 + c ^ 2 = 1) :
    -(c / s) ^ 2 ≠ 0 ∧ -(c / s) ^ 2 ≠ 1 := by
  refine ⟨neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero hc hs)), fun heq ↦ ?_⟩
  rw [neg_eq_iff_eq_neg, div_pow, div_eq_iff (pow_ne_zero 2 hs)] at heq
  rw [show c ^ 2 = -s ^ 2 by linear_combination heq, add_neg_cancel] at h1
  exact zero_ne_one h1

private lemma deriv2_comp_chain {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (φ φ' φ'' : 𝕜 → 𝕜) {y : 𝕜 → 𝕜} {s : Set 𝕜} (hs : IsOpen s)
    (hy_diff : ∀ t ∈ s, DifferentiableAt 𝕜 y t) {τ : 𝕜} (hτ : τ ∈ s)
    (hyd_diff : DifferentiableAt 𝕜 (deriv y) τ)
    (hφ1 : ∀ t ∈ s, HasDerivAt φ (φ' (y t)) (y t))
    (hφ2 : HasDerivAt (fun t ↦ φ' (y t)) (φ'' (y τ) * deriv y τ) τ) :
    deriv (deriv (fun t ↦ φ (y t))) τ =
        φ' (y τ) * deriv (deriv y) τ + φ'' (y τ) * deriv y τ ^ 2 ∧
      deriv (fun t ↦ φ (y t)) τ = φ' (y τ) * deriv y τ := by
  have hder1 : ∀ t ∈ s, HasDerivAt (fun x ↦ φ (y x)) (φ' (y t) * deriv y t) t := fun t ht ↦
    (hφ1 t ht).comp t (hy_diff t ht).hasDerivAt
  have hdw_eq : deriv (fun x ↦ φ (y x)) =ᶠ[𝓝 τ] fun t ↦ φ' (y t) * deriv y t :=
    eventuallyEq_of_mem (hs.mem_nhds hτ) fun t ht ↦ (hder1 t ht).deriv
  have hd2 := ((hφ2.fun_mul hyd_diff.hasDerivAt).congr_of_eventuallyEq hdw_eq).deriv
  refine ⟨?_, (hder1 τ hτ).deriv⟩; rw [hd2]; ring

/-- Potential $V_{\mathrm{hyp}}(\tau, y)$ for the hyperbolic form of $P_V$. -/
noncomputable def V_hyp (kInfSq kZeroSq γ δ τ y : ℝ) : ℝ :=
  -kInfSq / (2 * Real.sinh (y / 2) ^ 2) + kZeroSq / (2 * Real.cosh (y / 2) ^ 2) +
    (γ * Real.exp τ / 2) * Real.cosh y + (δ * Real.exp (2 * τ) / 4) * Real.cosh y ^ 2
/-- Definitional unfolding of `V_hyp`. -/
lemma V_hyp_def (kInfSq kZeroSq γ δ τ y : ℝ) : V_hyp kInfSq kZeroSq γ δ τ y =
    -kInfSq / (2 * Real.sinh (y / 2) ^ 2) + kZeroSq / (2 * Real.cosh (y / 2) ^ 2) +
      (γ * Real.exp τ / 2) * Real.cosh y + (δ * Real.exp (2 * τ) / 4) * Real.cosh y ^ 2 := rfl

/-- Explicit $y$-derivative of `V_hyp kInfSq kZeroSq γ δ τ y`. -/
noncomputable def V_hyp_deriv (kInfSq kZeroSq γ δ τ y : ℝ) : ℝ :=
  kInfSq * Real.cosh (y / 2) / (2 * Real.sinh (y / 2) ^ 3) -
    kZeroSq * Real.sinh (y / 2) / (2 * Real.cosh (y / 2) ^ 3) +
    (γ * Real.exp τ / 2) * Real.sinh y + (δ * Real.exp (2 * τ) / 2) * Real.cosh y * Real.sinh y
/-- Definitional unfolding of `V_hyp_deriv`. -/
lemma V_hyp_deriv_def (kInfSq kZeroSq γ δ τ y : ℝ) : V_hyp_deriv kInfSq kZeroSq γ δ τ y =
    kInfSq * Real.cosh (y / 2) / (2 * Real.sinh (y / 2) ^ 3) -
      kZeroSq * Real.sinh (y / 2) / (2 * Real.cosh (y / 2) ^ 3) +
      (γ * Real.exp τ / 2) * Real.sinh y +
      (δ * Real.exp (2 * τ) / 2) * Real.cosh y * Real.sinh y := rfl

/-- Exact derivative of `V_hyp kInfSq kZeroSq γ δ τ` away from $\sinh(y / 2) = 0$. -/
theorem hasDerivAt_V_hyp (kInfSq kZeroSq γ δ τ : ℝ) {y : ℝ} (hsinh : Real.sinh (y / 2) ≠ 0) :
    HasDerivAt (V_hyp kInfSq kZeroSq γ δ τ) (V_hyp_deriv kInfSq kZeroSq γ δ τ y) y := by
  have hy2 : HasDerivAt (fun z : ℝ ↦ z / 2) (1 / 2) y := (hasDerivAt_id y).div_const 2
  convert hasDerivAt_V_template hy2.sinh hy2.cosh (Real.hasDerivAt_cosh y) hsinh
    (Real.cosh_pos _).ne' (a := -kInfSq) (b := kZeroSq) (c := γ * Real.exp τ / 2)
    (d := δ * Real.exp (2 * τ) / 4) using 1
  · ext z; rw [V_hyp_def]
  · rw [V_hyp_deriv_def]; ring

/-- Predicate asserting that `y : ℝ → ℝ` is a classical $C^2$ solution of hyperbolic $P_V$,
$y''(\tau) = -V_{\mathrm{hyp}}'(\tau, y(\tau))$, on an open set `s ⊆ ℝ` with
$\sinh(y(\tau) / 2) \neq 0$. -/
def IsHyperbolicPainleveVOn (kInfSq kZeroSq γ δ : ℝ) (y : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ ContDiffOn ℝ 2 y s ∧ (∀ τ ∈ s, Real.sinh (y τ / 2) ≠ 0) ∧
    ∀ τ ∈ s, deriv (deriv y) τ = -V_hyp_deriv kInfSq kZeroSq γ δ τ (y τ)
/-- Definitional unfolding of `IsHyperbolicPainleveVOn`. -/
lemma isHyperbolicPainleveVOn_def (kInfSq kZeroSq γ δ : ℝ) (y : ℝ → ℝ) (s : Set ℝ) :
    IsHyperbolicPainleveVOn kInfSq kZeroSq γ δ y s =
      (IsOpen s ∧ ContDiffOn ℝ 2 y s ∧ (∀ τ ∈ s, Real.sinh (y τ / 2) ≠ 0) ∧
        ∀ τ ∈ s, deriv (deriv y) τ = -V_hyp_deriv kInfSq kZeroSq γ δ τ (y τ)) := rfl

section
variable {kInfSq kZeroSq γ δ : ℝ} {y y₁ y₂ : ℝ → ℝ} {s t : Set ℝ}

/-- Characterization of `IsHyperbolicPainleveVOn`. -/
@[simp, grind =]
lemma isHyperbolicPainleveVOn_iff : IsHyperbolicPainleveVOn kInfSq kZeroSq γ δ y s ↔
    IsOpen s ∧ ContDiffOn ℝ 2 y s ∧ (∀ τ ∈ s, Real.sinh (y τ / 2) ≠ 0) ∧
      ∀ τ ∈ s, deriv (deriv y) τ = -V_hyp_deriv kInfSq kZeroSq γ δ τ (y τ) := Iff.rfl
/-- Openness of the domain of a local hyperbolic $P_V$ solution. -/
theorem IsHyperbolicPainleveVOn.isOpen (hy : IsHyperbolicPainleveVOn kInfSq kZeroSq γ δ y s) :
    IsOpen s := hy.1
/-- $C^2$ regularity of a local hyperbolic $P_V$ solution on `s`. -/
theorem IsHyperbolicPainleveVOn.contDiffOn (hy : IsHyperbolicPainleveVOn kInfSq kZeroSq γ δ y s) :
    ContDiffOn ℝ 2 y s := hy.2.1
/-- Non-vanishing of $\sinh(y(\tau)/2)$ on the domain of a local hyperbolic $P_V$ solution. -/
theorem IsHyperbolicPainleveVOn.sinh_half_ne_zero
    (hy : IsHyperbolicPainleveVOn kInfSq kZeroSq γ δ y s) {τ : ℝ} (hτ : τ ∈ s) :
    Real.sinh (y τ / 2) ≠ 0 := hy.2.2.1 τ hτ
/-- Pointwise second-order differential identity for a local hyperbolic $P_V$ solution. -/
theorem IsHyperbolicPainleveVOn.deriv_deriv_eq
    (hy : IsHyperbolicPainleveVOn kInfSq kZeroSq γ δ y s) {τ : ℝ} (hτ : τ ∈ s) :
    deriv (deriv y) τ = -V_hyp_deriv kInfSq kZeroSq γ δ τ (y τ) := hy.2.2.2 τ hτ
/-- Continuity of a local hyperbolic $P_V$ solution on `s`. -/
theorem IsHyperbolicPainleveVOn.continuousOn
    (hy : IsHyperbolicPainleveVOn kInfSq kZeroSq γ δ y s) : ContinuousOn y s :=
  hy.contDiffOn.continuousOn
/-- Restriction of a local hyperbolic $P_V$ solution to an open subset. -/
theorem IsHyperbolicPainleveVOn.mono (hy : IsHyperbolicPainleveVOn kInfSq kZeroSq γ δ y t)
    (hst : s ⊆ t) (hs : IsOpen s) : IsHyperbolicPainleveVOn kInfSq kZeroSq γ δ y s :=
  ⟨hs, hy.contDiffOn.mono hst, fun _ hτ ↦ hy.sinh_half_ne_zero (hst hτ),
    fun _ hτ ↦ hy.deriv_deriv_eq (hst hτ)⟩
/-- Congruence of `IsHyperbolicPainleveVOn` under pointwise equality on `s`. -/
theorem IsHyperbolicPainleveVOn.congr (hy : IsHyperbolicPainleveVOn kInfSq kZeroSq γ δ y₁ s)
    (heq : EqOn y₁ y₂ s) : IsHyperbolicPainleveVOn kInfSq kZeroSq γ δ y₂ s := by
  refine ⟨hy.isOpen, hy.contDiffOn.congr heq.symm, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · rw [← heq hτ]; exact hy.sinh_half_ne_zero hτ
  · have hnhds : y₁ =ᶠ[𝓝 τ] y₂ := eventuallyEq_of_mem (hy.isOpen.mem_nhds hτ) heq
    rw [← hnhds.deriv.deriv_eq, ← heq hτ]; exact hy.deriv_deriv_eq hτ
end

/-- Potential $V_{\mathrm{trig}}(\tau, y)$ for the trigonometric form of $P_V$. -/
noncomputable def V_trig (kInfSq kZeroSq γ δ τ y : ℝ) : ℝ :=
  -kInfSq / (2 * Real.sin (y / 2) ^ 2) - kZeroSq / (2 * Real.cos (y / 2) ^ 2) -
    (γ * Real.exp τ / 2) * Real.cos y - (δ * Real.exp (2 * τ) / 4) * Real.cos y ^ 2
/-- Definitional unfolding of `V_trig`. -/
lemma V_trig_def (kInfSq kZeroSq γ δ τ y : ℝ) : V_trig kInfSq kZeroSq γ δ τ y =
    -kInfSq / (2 * Real.sin (y / 2) ^ 2) - kZeroSq / (2 * Real.cos (y / 2) ^ 2) -
      (γ * Real.exp τ / 2) * Real.cos y - (δ * Real.exp (2 * τ) / 4) * Real.cos y ^ 2 := rfl

/-- Explicit $y$-derivative of `V_trig kInfSq kZeroSq γ δ τ y`. -/
noncomputable def V_trig_deriv (kInfSq kZeroSq γ δ τ y : ℝ) : ℝ :=
  kInfSq * Real.cos (y / 2) / (2 * Real.sin (y / 2) ^ 3) -
    kZeroSq * Real.sin (y / 2) / (2 * Real.cos (y / 2) ^ 3) +
    (γ * Real.exp τ / 2) * Real.sin y + (δ * Real.exp (2 * τ) / 2) * Real.cos y * Real.sin y
/-- Definitional unfolding of `V_trig_deriv`. -/
lemma V_trig_deriv_def (kInfSq kZeroSq γ δ τ y : ℝ) : V_trig_deriv kInfSq kZeroSq γ δ τ y =
    kInfSq * Real.cos (y / 2) / (2 * Real.sin (y / 2) ^ 3) -
      kZeroSq * Real.sin (y / 2) / (2 * Real.cos (y / 2) ^ 3) +
      (γ * Real.exp τ / 2) * Real.sin y +
      (δ * Real.exp (2 * τ) / 2) * Real.cos y * Real.sin y := rfl

/-- Exact derivative of `V_trig kInfSq kZeroSq γ δ τ` away from $\sin(y/2) = 0$ and
$\cos(y/2) = 0$. -/
theorem hasDerivAt_V_trig (kInfSq kZeroSq γ δ τ : ℝ) {y : ℝ}
    (hsin : Real.sin (y / 2) ≠ 0) (hcos : Real.cos (y / 2) ≠ 0) :
    HasDerivAt (V_trig kInfSq kZeroSq γ δ τ) (V_trig_deriv kInfSq kZeroSq γ δ τ y) y := by
  have hy2 : HasDerivAt (fun z : ℝ ↦ z / 2) (1 / 2) y := (hasDerivAt_id y).div_const 2
  convert hasDerivAt_V_template hy2.sin hy2.cos (Real.hasDerivAt_cos y) hsin hcos
    (a := -kInfSq) (b := -kZeroSq) (c := -(γ * Real.exp τ / 2))
    (d := -(δ * Real.exp (2 * τ) / 4)) using 1
  · ext z; rw [V_trig_def]; ring
  · rw [V_trig_deriv_def]; ring

/-- Predicate asserting that `y : ℝ → ℝ` is a classical $C^2$ solution of trigonometric $P_V$,
$y''(\tau) = -V_{\mathrm{trig}}'(\tau, y(\tau))$, on an open set `s ⊆ ℝ` with
$\sin(y(\tau)/2) \neq 0$ and $\cos(y(\tau)/2) \neq 0$. -/
def IsTrigPainleveVOn (kInfSq kZeroSq γ δ : ℝ) (y : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ ContDiffOn ℝ 2 y s ∧ (∀ τ ∈ s, Real.sin (y τ / 2) ≠ 0 ∧ Real.cos (y τ / 2) ≠ 0) ∧
    ∀ τ ∈ s, deriv (deriv y) τ = -V_trig_deriv kInfSq kZeroSq γ δ τ (y τ)
/-- Definitional unfolding of `IsTrigPainleveVOn`. -/
lemma isTrigPainleveVOn_def (kInfSq kZeroSq γ δ : ℝ) (y : ℝ → ℝ) (s : Set ℝ) :
    IsTrigPainleveVOn kInfSq kZeroSq γ δ y s =
      (IsOpen s ∧ ContDiffOn ℝ 2 y s ∧
        (∀ τ ∈ s, Real.sin (y τ / 2) ≠ 0 ∧ Real.cos (y τ / 2) ≠ 0) ∧
        ∀ τ ∈ s, deriv (deriv y) τ = -V_trig_deriv kInfSq kZeroSq γ δ τ (y τ)) := rfl

section
variable {kInfSq kZeroSq γ δ : ℝ} {y y₁ y₂ : ℝ → ℝ} {s t : Set ℝ}

/-- Characterization of `IsTrigPainleveVOn`. -/
@[simp, grind =]
lemma isTrigPainleveVOn_iff : IsTrigPainleveVOn kInfSq kZeroSq γ δ y s ↔
    IsOpen s ∧ ContDiffOn ℝ 2 y s ∧
      (∀ τ ∈ s, Real.sin (y τ / 2) ≠ 0 ∧ Real.cos (y τ / 2) ≠ 0) ∧
      ∀ τ ∈ s, deriv (deriv y) τ = -V_trig_deriv kInfSq kZeroSq γ δ τ (y τ) := Iff.rfl
/-- Openness of the domain of a local trigonometric $P_V$ solution. -/
theorem IsTrigPainleveVOn.isOpen (hy : IsTrigPainleveVOn kInfSq kZeroSq γ δ y s) :
    IsOpen s := hy.1
/-- $C^2$ regularity of a local trigonometric $P_V$ solution on `s`. -/
theorem IsTrigPainleveVOn.contDiffOn (hy : IsTrigPainleveVOn kInfSq kZeroSq γ δ y s) :
    ContDiffOn ℝ 2 y s := hy.2.1
/-- Non-vanishing of $\sin(y(\tau)/2)$ on the domain of a local trigonometric $P_V$ solution. -/
theorem IsTrigPainleveVOn.sin_half_ne_zero (hy : IsTrigPainleveVOn kInfSq kZeroSq γ δ y s)
    {τ : ℝ} (hτ : τ ∈ s) : Real.sin (y τ / 2) ≠ 0 := (hy.2.2.1 τ hτ).1
/-- Non-vanishing of $\cos(y(\tau)/2)$ on the domain of a local trigonometric $P_V$ solution. -/
theorem IsTrigPainleveVOn.cos_half_ne_zero (hy : IsTrigPainleveVOn kInfSq kZeroSq γ δ y s)
    {τ : ℝ} (hτ : τ ∈ s) : Real.cos (y τ / 2) ≠ 0 := (hy.2.2.1 τ hτ).2
/-- Pointwise second-order differential identity for a local trigonometric $P_V$ solution. -/
theorem IsTrigPainleveVOn.deriv_deriv_eq (hy : IsTrigPainleveVOn kInfSq kZeroSq γ δ y s)
    {τ : ℝ} (hτ : τ ∈ s) :
    deriv (deriv y) τ = -V_trig_deriv kInfSq kZeroSq γ δ τ (y τ) := hy.2.2.2 τ hτ
/-- Continuity of a local trigonometric $P_V$ solution on `s`. -/
theorem IsTrigPainleveVOn.continuousOn (hy : IsTrigPainleveVOn kInfSq kZeroSq γ δ y s) :
    ContinuousOn y s := hy.contDiffOn.continuousOn
/-- Restriction of a local trigonometric $P_V$ solution to an open subset. -/
theorem IsTrigPainleveVOn.mono (hy : IsTrigPainleveVOn kInfSq kZeroSq γ δ y t)
    (hst : s ⊆ t) (hs : IsOpen s) : IsTrigPainleveVOn kInfSq kZeroSq γ δ y s :=
  ⟨hs, hy.contDiffOn.mono hst, fun _ hτ ↦ hy.2.2.1 _ (hst hτ),
    fun _ hτ ↦ hy.deriv_deriv_eq (hst hτ)⟩
/-- Congruence of `IsTrigPainleveVOn` under pointwise equality on `s`. -/
theorem IsTrigPainleveVOn.congr (hy : IsTrigPainleveVOn kInfSq kZeroSq γ δ y₁ s)
    (heq : EqOn y₁ y₂ s) : IsTrigPainleveVOn kInfSq kZeroSq γ δ y₂ s := by
  refine ⟨hy.isOpen, hy.contDiffOn.congr heq.symm, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · rw [← heq hτ]; exact hy.2.2.1 τ hτ
  · have hnhds : y₁ =ᶠ[𝓝 τ] y₂ := eventuallyEq_of_mem (hy.isOpen.mem_nhds hτ) heq
    rw [← hnhds.deriv.deriv_eq, ← heq hτ]; exact hy.deriv_deriv_eq hτ
end

private lemma hasDerivAt_real_coth_sq {z : ℝ} (hsinh : Real.sinh (z / 2) ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (Real.cosh (x / 2) / Real.sinh (x / 2)) ^ 2)
      (-Real.cosh (z / 2) / Real.sinh (z / 2) ^ 3) z := by
  have hz2 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
  convert (hz2.cosh.fun_div hz2.sinh hsinh).fun_pow 2 using 1
  have hid := Real.cosh_sq_sub_sinh_sq (z / 2); generalize Real.sinh (z / 2) = S at hsinh hid ⊢
  generalize Real.cosh (z / 2) = C at hid ⊢; norm_num; field_simp; linear_combination C * hid

private lemma hasDerivAt_real_neg_cot_sq {z : ℝ} (hsin : Real.sin (z / 2) ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ -(Real.cos (x / 2) / Real.sin (x / 2)) ^ 2)
      (Real.cos (z / 2) / Real.sin (z / 2) ^ 3) z := by
  have hz2 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
  convert ((hz2.cos.fun_div hz2.sin hsin).fun_pow 2).fun_neg using 1
  have hid := Real.sin_sq_add_cos_sq (z / 2); generalize Real.sin (z / 2) = s at hsin hid ⊢
  generalize Real.cos (z / 2) = c at hid ⊢; norm_num; field_simp; linear_combination -c * hid

private lemma modifiedPV_pullback_iff_real {kInfSq kZeroSq γ δ : ℝ} {y : ℝ → ℝ} {s : Set ℝ}
    (φ φ' φ'' : ℝ → ℝ) (V' : ℝ → ℝ → ℝ) (hy_cont : ContinuousOn y s)
    (hφ_cd : ∀ τ ∈ s, ContDiffAt ℝ 2 φ (y τ) ∧ HasDerivAt φ (φ' (y τ)) (y τ) ∧ φ' (y τ) ≠ 0)
    (hcd_fwd : ContDiffOn ℝ 2 y s → ContDiffOn ℝ 2 (fun τ ↦ φ (y τ)) s)
    (hne : ∀ τ ∈ s, φ (y τ) ≠ 0 ∧ φ (y τ) ≠ 1)
    (hφ2 : IsOpen s → ContDiffOn ℝ 2 y s → ∀ {τ : ℝ}, τ ∈ s →
      HasDerivAt (fun t ↦ φ' (y t)) (φ'' (y τ) * deriv y τ) τ)
    (halg : ∀ τ ∈ s, φ' (y τ) * deriv (deriv y) τ + φ'' (y τ) * deriv y τ ^ 2 -
        modifiedPainleveVRHS kInfSq kZeroSq γ δ τ (φ (y τ)) (φ' (y τ) * deriv y τ) =
      φ' (y τ) * (deriv (deriv y) τ + V' τ (y τ))) :
    IsModifiedPainleveVOn kInfSq kZeroSq γ δ (fun τ ↦ φ (y τ)) s ↔
      (IsOpen s ∧ ContDiffOn ℝ 2 y s ∧ ∀ τ ∈ s, deriv (deriv y) τ = -V' τ (y τ)) := by
  have hrel : ∀ (hs : IsOpen s) (hy_cd : ContDiffOn ℝ 2 y s) {τ : ℝ}, τ ∈ s →
      deriv (deriv (fun t ↦ φ (y t))) τ -
          modifiedPainleveVRHS kInfSq kZeroSq γ δ τ (φ (y τ)) (deriv (fun t ↦ φ (y t)) τ) =
        φ' (y τ) * (deriv (deriv y) τ + V' τ (y τ)) := fun hs hy_cd τ hτ ↦ by
    have hy_diff : ∀ t ∈ s, DifferentiableAt ℝ y t := fun t ht ↦
      (hy_cd.contDiffAt (hs.mem_nhds ht)).differentiableAt (by norm_num)
    have hyd_diff : DifferentiableAt ℝ (deriv y) τ :=
      ((hy_cd.deriv_of_isOpen hs (by norm_num)).contDiffAt
        (hs.mem_nhds hτ)).differentiableAt one_ne_zero
    have hd2 := deriv2_comp_chain φ φ' φ'' hs hy_diff hτ hyd_diff
      (fun t ht ↦ (hφ_cd t ht).2.1) (hφ2 hs hy_cd hτ)
    rw [hd2.1, hd2.2]; exact halg τ hτ
  constructor
  · intro hw
    have hy_cd := contDiffOn_of_continuousOn_comp hw.isOpen hy_cont hw.contDiffOn
      fun τ hτ ↦ ⟨(hφ_cd τ hτ).1, φ' (y τ), (hφ_cd τ hτ).2.1, (hφ_cd τ hτ).2.2⟩
    refine ⟨hw.isOpen, hy_cd, fun τ hτ ↦ ?_⟩
    have ha := hrel hw.isOpen hy_cd hτ; rw [hw.deriv_deriv_eq hτ, sub_self] at ha
    linarith [(mul_eq_zero.mp ha.symm).resolve_left (hφ_cd τ hτ).2.2]
  · rintro ⟨hs, hy_cd, hode⟩
    refine ⟨hs, hcd_fwd hy_cd, hne, fun τ hτ ↦ ?_⟩
    have ha := hrel hs hy_cd hτ; rw [hode τ hτ, neg_add_cancel, mul_zero] at ha
    exact sub_eq_zero.mp ha

/-- **Hyperbolic transformation equivalence:** assuming `y` is continuous on `s` and satisfies
$\sinh(y(\tau)/2) \neq 0$ on `s`, $w(\tau) = \coth^2(y(\tau)/2)$ solves modified $P_V$ on `s`
iff $y$ solves hyperbolic $P_V$ on `s`. -/
theorem isModifiedPainleveVOn_coth_sq_iff_isHyperbolicPainleveVOn
    {kInfSq kZeroSq γ δ : ℝ} {y : ℝ → ℝ} {s : Set ℝ}
    (hy_cont : ContinuousOn y s) (hsinh : ∀ τ ∈ s, Real.sinh (y τ / 2) ≠ 0) :
    IsModifiedPainleveVOn kInfSq kZeroSq γ δ
        (fun τ ↦ (Real.cosh (y τ / 2) / Real.sinh (y τ / 2)) ^ 2) s ↔
      IsHyperbolicPainleveVOn kInfSq kZeroSq γ δ y s := by
  let φ : ℝ → ℝ := fun z ↦ (Real.cosh (z / 2) / Real.sinh (z / 2)) ^ 2
  let φ' : ℝ → ℝ := fun z ↦ -Real.cosh (z / 2) / Real.sinh (z / 2) ^ 3
  let φ'' : ℝ → ℝ := fun x ↦
    (3 * Real.cosh (x / 2) ^ 2 - Real.sinh (x / 2) ^ 2) / (2 * Real.sinh (x / 2) ^ 4)
  have hmain := modifiedPV_pullback_iff_real (kInfSq := kInfSq) (kZeroSq := kZeroSq) (γ := γ)
    (δ := δ) φ φ' φ'' (V_hyp_deriv kInfSq kZeroSq γ δ) hy_cont
    (fun τ hτ ↦ by
      have hs0 := hsinh τ hτ
      have hcd2 : ContDiff ℝ 2 (fun z : ℝ ↦ z / 2) := contDiff_id.div_const 2
      exact ⟨((Real.contDiff_cosh.comp hcd2).contDiffAt.div
        (Real.contDiff_sinh.comp hcd2).contDiffAt hs0).pow 2, hasDerivAt_real_coth_sq hs0,
        div_ne_zero (neg_ne_zero.mpr (Real.cosh_pos _).ne') (pow_ne_zero 3 hs0)⟩)
    (fun hy_cd ↦ ((Real.contDiff_cosh.comp_contDiffOn (hy_cd.div_const 2)).div
      (Real.contDiff_sinh.comp_contDiffOn (hy_cd.div_const 2)) hsinh).pow 2)
    (fun τ hτ ↦ coth_sq_ne_zero_and_ne_one (hsinh τ hτ) (Real.cosh_pos _).ne'
      (Real.cosh_sq_sub_sinh_sq _))
    (fun hs hy_cd τ hτ ↦ by
      have hy2 := ((hy_cd.contDiffAt (hs.mem_nhds hτ)).differentiableAt
        (by norm_num)).hasDerivAt.div_const 2
      have hs0 := hsinh τ hτ
      convert hy2.cosh.fun_neg.fun_div (hy2.sinh.fun_pow 3) (pow_ne_zero 3 hs0) using 1
      dsimp only [φ'']; generalize Real.sinh (y τ / 2) = S at hs0 ⊢
      generalize Real.cosh (y τ / 2) = C; field_simp; ring)
    (fun τ hτ ↦ by
      dsimp only [φ, φ', φ'']; rw [modifiedPainleveVRHS_def, V_hyp_deriv_def,
        show Real.sinh (y τ) = 2 * Real.sinh (y τ / 2) * Real.cosh (y τ / 2) by
          simpa [two_mul] using Real.sinh_two_mul (y τ / 2),
        show Real.cosh (y τ) = Real.cosh (y τ / 2) ^ 2 + Real.sinh (y τ / 2) ^ 2 by
          simpa [two_mul, sq] using Real.cosh_add (y τ / 2) (y τ / 2)]
      exact alg_coth_sq_ode (hsinh τ hτ) (Real.cosh_pos _).ne' (Real.cosh_sq_sub_sinh_sq _))
  exact hmain.trans ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, hsinh, c⟩, fun ⟨a, b, _, c⟩ ↦ ⟨a, b, c⟩⟩

/-- Direct forward implication from `IsHyperbolicPainleveVOn` to `IsModifiedPainleveVOn` for
$w = \coth^2(y / 2)$. -/
theorem IsHyperbolicPainleveVOn.isModifiedPainleveVOn_coth_sq
    {kInfSq kZeroSq γ δ : ℝ} {y : ℝ → ℝ} {s : Set ℝ}
    (hy : IsHyperbolicPainleveVOn kInfSq kZeroSq γ δ y s) :
    IsModifiedPainleveVOn kInfSq kZeroSq γ δ
      (fun τ ↦ (Real.cosh (y τ / 2) / Real.sinh (y τ / 2)) ^ 2) s :=
  (isModifiedPainleveVOn_coth_sq_iff_isHyperbolicPainleveVOn hy.continuousOn hy.2.2.1).mpr hy

/-- **Trigonometric transformation equivalence (`eqn:trigform`):** assuming `y` is continuous on `s`
and satisfies $\sin(y(\tau)/2) \neq 0$ and $\cos(y(\tau)/2) \neq 0$ on `s`,
$w(\tau) = -\cot^2(y(\tau)/2)$ solves modified $P_V$ on `s` iff $y$ solves trigonometric $P_V$
on `s`. -/
theorem isModifiedPainleveVOn_neg_cot_sq_iff_isTrigPainleveVOn
    {kInfSq kZeroSq γ δ : ℝ} {y : ℝ → ℝ} {s : Set ℝ} (hy_cont : ContinuousOn y s)
    (htrig : ∀ τ ∈ s, Real.sin (y τ / 2) ≠ 0 ∧ Real.cos (y τ / 2) ≠ 0) :
    IsModifiedPainleveVOn kInfSq kZeroSq γ δ
        (fun τ ↦ -(Real.cos (y τ / 2) / Real.sin (y τ / 2)) ^ 2) s ↔
      IsTrigPainleveVOn kInfSq kZeroSq γ δ y s := by
  let φ : ℝ → ℝ := fun z ↦ -(Real.cos (z / 2) / Real.sin (z / 2)) ^ 2
  let φ' : ℝ → ℝ := fun z ↦ Real.cos (z / 2) / Real.sin (z / 2) ^ 3
  let φ'' : ℝ → ℝ := fun x ↦
    -((Real.sin (x / 2) ^ 2 + 3 * Real.cos (x / 2) ^ 2) / (2 * Real.sin (x / 2) ^ 4))
  have hmain := modifiedPV_pullback_iff_real (kInfSq := kInfSq) (kZeroSq := kZeroSq) (γ := γ)
    (δ := δ) φ φ' φ'' (V_trig_deriv kInfSq kZeroSq γ δ) hy_cont
    (fun τ hτ ↦ by
      obtain ⟨hs0, hc0⟩ := htrig τ hτ
      have hcd2 : ContDiff ℝ 2 (fun z : ℝ ↦ z / 2) := contDiff_id.div_const 2
      exact ⟨((Real.contDiff_cos.comp hcd2).contDiffAt.div
        (Real.contDiff_sin.comp hcd2).contDiffAt hs0).pow 2 |>.neg, hasDerivAt_real_neg_cot_sq hs0,
        div_ne_zero hc0 (pow_ne_zero 3 hs0)⟩)
    (fun hy_cd ↦ (((Real.contDiff_cos.comp_contDiffOn (hy_cd.div_const 2)).div
      (Real.contDiff_sin.comp_contDiffOn (hy_cd.div_const 2)) fun τ hτ ↦ (htrig τ hτ).1).pow 2).neg)
    (fun τ hτ ↦ neg_cot_sq_ne_zero_and_ne_one (htrig τ hτ).1 (htrig τ hτ).2
      (Real.sin_sq_add_cos_sq _))
    (fun hs hy_cd τ hτ ↦ by
      have hy2 := ((hy_cd.contDiffAt (hs.mem_nhds hτ)).differentiableAt
        (by norm_num)).hasDerivAt.div_const 2
      have hs0 := (htrig τ hτ).1
      convert hy2.cos.fun_div (hy2.sin.fun_pow 3) (pow_ne_zero 3 hs0) using 1
      dsimp only [φ'']; generalize Real.sin (y τ / 2) = s at hs0 ⊢
      generalize Real.cos (y τ / 2) = c; field_simp; ring)
    (fun τ hτ ↦ by
      dsimp only [φ, φ', φ'']; rw [modifiedPainleveVRHS_def, V_trig_deriv_def,
        show Real.sin (y τ) = 2 * Real.sin (y τ / 2) * Real.cos (y τ / 2) by
          simpa [two_mul] using Real.sin_two_mul (y τ / 2),
        show Real.cos (y τ) = Real.cos (y τ / 2) ^ 2 - Real.sin (y τ / 2) ^ 2 by
          simpa [two_mul] using Real.cos_two_mul' (y τ / 2)]
      have h := alg_neg_cot_sq_ode (kInfSq := kInfSq) (kZeroSq := kZeroSq) (γ := γ) (δ := δ)
        (E := Real.exp τ) (E2 := Real.exp (2 * τ)) (y' := deriv y τ) (y'' := deriv (deriv y) τ)
        (htrig τ hτ).1 (htrig τ hτ).2 (Real.sin_sq_add_cos_sq (y τ / 2))
      dsimp only at h; linarith)
  exact hmain.trans ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, htrig, c⟩, fun ⟨a, b, _, c⟩ ↦ ⟨a, b, c⟩⟩

/-- Direct forward implication from `IsTrigPainleveVOn` to `IsModifiedPainleveVOn` for
$w = -\cot^2(y / 2)$. -/
theorem IsTrigPainleveVOn.isModifiedPainleveVOn_neg_cot_sq
    {kInfSq kZeroSq γ δ : ℝ} {y : ℝ → ℝ} {s : Set ℝ}
    (hy : IsTrigPainleveVOn kInfSq kZeroSq γ δ y s) :
    IsModifiedPainleveVOn kInfSq kZeroSq γ δ
      (fun τ ↦ -(Real.cos (y τ / 2) / Real.sin (y τ / 2)) ^ 2) s :=
  (isModifiedPainleveVOn_neg_cot_sq_iff_isTrigPainleveVOn hy.continuousOn hy.2.2.1).mpr hy

/-! ### 3. Complex Holomorphic Forms and the Transformation `y ↦ i * y` -/

/-- Complex holomorphic right-hand side of the modified fifth Painlevé equation. -/
noncomputable def modifiedPainleveVComplexRHS (kInfSq kZeroSq γ δ τ w w' : ℂ) : ℂ :=
  (1 / (2 * w) + 1 / (w - 1)) * w' ^ 2 +
    (1 / 2 : ℂ) * (w - 1) ^ 2 * (kInfSq * w - kZeroSq / w) +
    γ * Complex.exp τ * w + δ * Complex.exp (2 * τ) * w * (w + 1) / (w - 1)
/-- Definitional unfolding of `modifiedPainleveVComplexRHS`. -/
lemma modifiedPainleveVComplexRHS_def (kInfSq kZeroSq γ δ τ w w' : ℂ) :
    modifiedPainleveVComplexRHS kInfSq kZeroSq γ δ τ w w' =
      (1 / (2 * w) + 1 / (w - 1)) * w' ^ 2 +
        (1 / 2 : ℂ) * (w - 1) ^ 2 * (kInfSq * w - kZeroSq / w) +
        γ * Complex.exp τ * w + δ * Complex.exp (2 * τ) * w * (w + 1) / (w - 1) := rfl

/-- Predicate asserting that `w : ℂ → ℂ` is a complex holomorphic solution of modified $P_V$ on an
open set `s ⊆ ℂ` avoiding `w = 0` and `w = 1`. -/
def IsModifiedPainleveVComplexOn (kInfSq kZeroSq γ δ : ℂ) (w : ℂ → ℂ) (s : Set ℂ) : Prop :=
  IsOpen s ∧ DifferentiableOn ℂ w s ∧ (∀ τ ∈ s, w τ ≠ 0 ∧ w τ ≠ 1) ∧
    ∀ τ ∈ s, deriv (deriv w) τ = modifiedPainleveVComplexRHS kInfSq kZeroSq γ δ τ (w τ) (deriv w τ)
/-- Definitional unfolding of `IsModifiedPainleveVComplexOn`. -/
lemma isModifiedPainleveVComplexOn_def (kInfSq kZeroSq γ δ : ℂ) (w : ℂ → ℂ) (s : Set ℂ) :
    IsModifiedPainleveVComplexOn kInfSq kZeroSq γ δ w s =
      (IsOpen s ∧ DifferentiableOn ℂ w s ∧ (∀ τ ∈ s, w τ ≠ 0 ∧ w τ ≠ 1) ∧ ∀ τ ∈ s,
        deriv (deriv w) τ = modifiedPainleveVComplexRHS kInfSq kZeroSq γ δ τ (w τ) (deriv w τ)) :=
  rfl

section
variable {kInfSq kZeroSq γ δ : ℂ} {w : ℂ → ℂ} {s : Set ℂ}

/-- Characterization of `IsModifiedPainleveVComplexOn`. -/
@[simp, grind =]
lemma isModifiedPainleveVComplexOn_iff : IsModifiedPainleveVComplexOn kInfSq kZeroSq γ δ w s ↔
    IsOpen s ∧ DifferentiableOn ℂ w s ∧ (∀ τ ∈ s, w τ ≠ 0 ∧ w τ ≠ 1) ∧ ∀ τ ∈ s,
      deriv (deriv w) τ = modifiedPainleveVComplexRHS kInfSq kZeroSq γ δ τ (w τ) (deriv w τ) :=
  Iff.rfl
/-- Openness of the domain of a complex modified $P_V$ solution. -/
theorem IsModifiedPainleveVComplexOn.isOpen
    (hw : IsModifiedPainleveVComplexOn kInfSq kZeroSq γ δ w s) : IsOpen s := hw.1
/-- Complex differentiability of a complex modified $P_V$ solution on `s`. -/
theorem IsModifiedPainleveVComplexOn.differentiableOn
    (hw : IsModifiedPainleveVComplexOn kInfSq kZeroSq γ δ w s) : DifferentiableOn ℂ w s := hw.2.1
/-- Smoothness (`ContDiffOn ℂ ⊤`) of a complex modified $P_V$ solution on `s`. -/
theorem IsModifiedPainleveVComplexOn.contDiffOn
    (hw : IsModifiedPainleveVComplexOn kInfSq kZeroSq γ δ w s) : ContDiffOn ℂ ⊤ w s :=
  hw.differentiableOn.contDiffOn hw.isOpen
/-- Values of a complex modified $P_V$ solution on `s` avoid `0` and `1`. -/
theorem IsModifiedPainleveVComplexOn.ne_zero_and_ne_one
    (hw : IsModifiedPainleveVComplexOn kInfSq kZeroSq γ δ w s) {τ : ℂ} (hτ : τ ∈ s) :
    w τ ≠ 0 ∧ w τ ≠ 1 := hw.2.2.1 τ hτ
/-- Pointwise second-order differential identity for a complex modified $P_V$ solution. -/
theorem IsModifiedPainleveVComplexOn.deriv_deriv_eq
    (hw : IsModifiedPainleveVComplexOn kInfSq kZeroSq γ δ w s) {τ : ℂ} (hτ : τ ∈ s) :
    deriv (deriv w) τ = modifiedPainleveVComplexRHS kInfSq kZeroSq γ δ τ (w τ) (deriv w τ) :=
  hw.2.2.2 τ hτ
end

/-- Complex hyperbolic potential $V_{\mathrm{hyp}}(\tau, y)$ on `ℂ`. -/
noncomputable def V_hypComplex (kInfSq kZeroSq γ δ τ y : ℂ) : ℂ :=
  -kInfSq / (2 * Complex.sinh (y / 2) ^ 2) + kZeroSq / (2 * Complex.cosh (y / 2) ^ 2) +
    (γ * Complex.exp τ / 2) * Complex.cosh y + (δ * Complex.exp (2 * τ) / 4) * Complex.cosh y ^ 2
/-- Definitional unfolding of `V_hypComplex`. -/
lemma V_hypComplex_def (kInfSq kZeroSq γ δ τ y : ℂ) : V_hypComplex kInfSq kZeroSq γ δ τ y =
    -kInfSq / (2 * Complex.sinh (y / 2) ^ 2) + kZeroSq / (2 * Complex.cosh (y / 2) ^ 2) +
      (γ * Complex.exp τ / 2) * Complex.cosh y +
      (δ * Complex.exp (2 * τ) / 4) * Complex.cosh y ^ 2 := rfl

/-- Explicit $y$-derivative of `V_hypComplex kInfSq kZeroSq γ δ τ y`. -/
noncomputable def V_hypComplex_deriv (kInfSq kZeroSq γ δ τ y : ℂ) : ℂ :=
  kInfSq * Complex.cosh (y / 2) / (2 * Complex.sinh (y / 2) ^ 3) -
    kZeroSq * Complex.sinh (y / 2) / (2 * Complex.cosh (y / 2) ^ 3) +
    (γ * Complex.exp τ / 2) * Complex.sinh y +
    (δ * Complex.exp (2 * τ) / 2) * Complex.cosh y * Complex.sinh y
/-- Definitional unfolding of `V_hypComplex_deriv`. -/
lemma V_hypComplex_deriv_def (kInfSq kZeroSq γ δ τ y : ℂ) :
    V_hypComplex_deriv kInfSq kZeroSq γ δ τ y =
      kInfSq * Complex.cosh (y / 2) / (2 * Complex.sinh (y / 2) ^ 3) -
        kZeroSq * Complex.sinh (y / 2) / (2 * Complex.cosh (y / 2) ^ 3) +
        (γ * Complex.exp τ / 2) * Complex.sinh y +
        (δ * Complex.exp (2 * τ) / 2) * Complex.cosh y * Complex.sinh y := rfl

/-- Exact complex derivative of `V_hypComplex kInfSq kZeroSq γ δ τ` away from
$\sinh(y / 2) = 0$ and $\cosh(y / 2) = 0$. -/
theorem hasDerivAt_V_hypComplex (kInfSq kZeroSq γ δ τ : ℂ) {y : ℂ}
    (hsinh : Complex.sinh (y / 2) ≠ 0) (hcosh : Complex.cosh (y / 2) ≠ 0) :
    HasDerivAt (V_hypComplex kInfSq kZeroSq γ δ τ)
      (V_hypComplex_deriv kInfSq kZeroSq γ δ τ y) y := by
  have hy2 : HasDerivAt (fun z : ℂ ↦ z / 2) (1 / 2) y := (hasDerivAt_id y).div_const 2
  convert hasDerivAt_V_template hy2.csinh hy2.ccosh (Complex.hasDerivAt_cosh y) hsinh hcosh
    (a := -kInfSq) (b := kZeroSq) (c := γ * Complex.exp τ / 2)
    (d := δ * Complex.exp (2 * τ) / 4) using 1
  · ext z; rw [V_hypComplex_def]
  · rw [V_hypComplex_deriv_def]; ring

/-- Predicate asserting that `y : ℂ → ℂ` is a complex holomorphic solution of hyperbolic $P_V$ on
an open set `s ⊆ ℂ` avoiding $\sinh(y(\tau)/2) = 0$ and $\cosh(y(\tau)/2) = 0$. -/
def IsHyperbolicPainleveVComplexOn (kInfSq kZeroSq γ δ : ℂ) (y : ℂ → ℂ) (s : Set ℂ) : Prop :=
  IsOpen s ∧ DifferentiableOn ℂ y s ∧
    (∀ τ ∈ s, Complex.sinh (y τ / 2) ≠ 0 ∧ Complex.cosh (y τ / 2) ≠ 0) ∧
    ∀ τ ∈ s, deriv (deriv y) τ = -V_hypComplex_deriv kInfSq kZeroSq γ δ τ (y τ)
/-- Definitional unfolding of `IsHyperbolicPainleveVComplexOn`. -/
lemma isHyperbolicPainleveVComplexOn_def (kInfSq kZeroSq γ δ : ℂ) (y : ℂ → ℂ) (s : Set ℂ) :
    IsHyperbolicPainleveVComplexOn kInfSq kZeroSq γ δ y s =
      (IsOpen s ∧ DifferentiableOn ℂ y s ∧
        (∀ τ ∈ s, Complex.sinh (y τ / 2) ≠ 0 ∧ Complex.cosh (y τ / 2) ≠ 0) ∧
        ∀ τ ∈ s, deriv (deriv y) τ = -V_hypComplex_deriv kInfSq kZeroSq γ δ τ (y τ)) := rfl

section
variable {kInfSq kZeroSq γ δ : ℂ} {y : ℂ → ℂ} {s : Set ℂ}

/-- Characterization of `IsHyperbolicPainleveVComplexOn`. -/
@[simp, grind =]
lemma isHyperbolicPainleveVComplexOn_iff : IsHyperbolicPainleveVComplexOn kInfSq kZeroSq γ δ y s ↔
    IsOpen s ∧ DifferentiableOn ℂ y s ∧
      (∀ τ ∈ s, Complex.sinh (y τ / 2) ≠ 0 ∧ Complex.cosh (y τ / 2) ≠ 0) ∧
      ∀ τ ∈ s, deriv (deriv y) τ = -V_hypComplex_deriv kInfSq kZeroSq γ δ τ (y τ) := Iff.rfl
/-- Openness of the domain of a complex hyperbolic $P_V$ solution. -/
theorem IsHyperbolicPainleveVComplexOn.isOpen
    (hy : IsHyperbolicPainleveVComplexOn kInfSq kZeroSq γ δ y s) : IsOpen s := hy.1
/-- Complex differentiability of a complex hyperbolic $P_V$ solution on `s`. -/
theorem IsHyperbolicPainleveVComplexOn.differentiableOn
    (hy : IsHyperbolicPainleveVComplexOn kInfSq kZeroSq γ δ y s) : DifferentiableOn ℂ y s := hy.2.1
/-- Smoothness (`ContDiffOn ℂ ⊤`) of a complex hyperbolic $P_V$ solution on `s`. -/
theorem IsHyperbolicPainleveVComplexOn.contDiffOn
    (hy : IsHyperbolicPainleveVComplexOn kInfSq kZeroSq γ δ y s) : ContDiffOn ℂ ⊤ y s :=
  hy.differentiableOn.contDiffOn hy.isOpen
/-- Non-vanishing of $\sinh(y/2)$ and $\cosh(y/2)$ for a complex hyperbolic $P_V$ solution. -/
theorem IsHyperbolicPainleveVComplexOn.sinh_and_cosh_ne_zero
    (hy : IsHyperbolicPainleveVComplexOn kInfSq kZeroSq γ δ y s) {τ : ℂ} (hτ : τ ∈ s) :
    Complex.sinh (y τ / 2) ≠ 0 ∧ Complex.cosh (y τ / 2) ≠ 0 := hy.2.2.1 τ hτ
/-- Pointwise second-order differential identity for a complex hyperbolic $P_V$ solution. -/
theorem IsHyperbolicPainleveVComplexOn.deriv_deriv_eq
    (hy : IsHyperbolicPainleveVComplexOn kInfSq kZeroSq γ δ y s) {τ : ℂ} (hτ : τ ∈ s) :
    deriv (deriv y) τ = -V_hypComplex_deriv kInfSq kZeroSq γ δ τ (y τ) := hy.2.2.2 τ hτ
end

/-- Complex trigonometric potential $V_{\mathrm{trig}}(\tau, y)$ on `ℂ`. -/
noncomputable def V_trigComplex (kInfSq kZeroSq γ δ τ y : ℂ) : ℂ :=
  -kInfSq / (2 * Complex.sin (y / 2) ^ 2) - kZeroSq / (2 * Complex.cos (y / 2) ^ 2) -
    (γ * Complex.exp τ / 2) * Complex.cos y - (δ * Complex.exp (2 * τ) / 4) * Complex.cos y ^ 2
/-- Definitional unfolding of `V_trigComplex`. -/
lemma V_trigComplex_def (kInfSq kZeroSq γ δ τ y : ℂ) : V_trigComplex kInfSq kZeroSq γ δ τ y =
    -kInfSq / (2 * Complex.sin (y / 2) ^ 2) - kZeroSq / (2 * Complex.cos (y / 2) ^ 2) -
      (γ * Complex.exp τ / 2) * Complex.cos y -
      (δ * Complex.exp (2 * τ) / 4) * Complex.cos y ^ 2 := rfl

/-- Explicit $y$-derivative of `V_trigComplex kInfSq kZeroSq γ δ τ y`. -/
noncomputable def V_trigComplex_deriv (kInfSq kZeroSq γ δ τ y : ℂ) : ℂ :=
  kInfSq * Complex.cos (y / 2) / (2 * Complex.sin (y / 2) ^ 3) -
    kZeroSq * Complex.sin (y / 2) / (2 * Complex.cos (y / 2) ^ 3) +
    (γ * Complex.exp τ / 2) * Complex.sin y +
    (δ * Complex.exp (2 * τ) / 2) * Complex.cos y * Complex.sin y
/-- Definitional unfolding of `V_trigComplex_deriv`. -/
lemma V_trigComplex_deriv_def (kInfSq kZeroSq γ δ τ y : ℂ) :
    V_trigComplex_deriv kInfSq kZeroSq γ δ τ y =
      kInfSq * Complex.cos (y / 2) / (2 * Complex.sin (y / 2) ^ 3) -
        kZeroSq * Complex.sin (y / 2) / (2 * Complex.cos (y / 2) ^ 3) +
        (γ * Complex.exp τ / 2) * Complex.sin y +
        (δ * Complex.exp (2 * τ) / 2) * Complex.cos y * Complex.sin y := rfl

/-- Exact complex derivative of `V_trigComplex kInfSq kZeroSq γ δ τ` away from
$\sin(y / 2) = 0$ and $\cos(y / 2) = 0$. -/
theorem hasDerivAt_V_trigComplex (kInfSq kZeroSq γ δ τ : ℂ) {y : ℂ}
    (hsin : Complex.sin (y / 2) ≠ 0) (hcos : Complex.cos (y / 2) ≠ 0) :
    HasDerivAt (V_trigComplex kInfSq kZeroSq γ δ τ)
      (V_trigComplex_deriv kInfSq kZeroSq γ δ τ y) y := by
  have hy2 : HasDerivAt (fun z : ℂ ↦ z / 2) (1 / 2) y := (hasDerivAt_id y).div_const 2
  convert hasDerivAt_V_template hy2.csin hy2.ccos (Complex.hasDerivAt_cos y) hsin hcos
    (a := -kInfSq) (b := -kZeroSq) (c := -(γ * Complex.exp τ / 2))
    (d := -(δ * Complex.exp (2 * τ) / 4)) using 1
  · ext z; rw [V_trigComplex_def]; ring
  · rw [V_trigComplex_deriv_def]; ring

/-- Predicate asserting that `y : ℂ → ℂ` is a complex holomorphic solution of trigonometric $P_V$
on an open set `s ⊆ ℂ` avoiding $\sin(y(\tau)/2) = 0$ and $\cos(y(\tau)/2) = 0$. -/
def IsTrigPainleveVComplexOn (kInfSq kZeroSq γ δ : ℂ) (y : ℂ → ℂ) (s : Set ℂ) : Prop :=
  IsOpen s ∧ DifferentiableOn ℂ y s ∧
    (∀ τ ∈ s, Complex.sin (y τ / 2) ≠ 0 ∧ Complex.cos (y τ / 2) ≠ 0) ∧
    ∀ τ ∈ s, deriv (deriv y) τ = -V_trigComplex_deriv kInfSq kZeroSq γ δ τ (y τ)
/-- Definitional unfolding of `IsTrigPainleveVComplexOn`. -/
lemma isTrigPainleveVComplexOn_def (kInfSq kZeroSq γ δ : ℂ) (y : ℂ → ℂ) (s : Set ℂ) :
    IsTrigPainleveVComplexOn kInfSq kZeroSq γ δ y s =
      (IsOpen s ∧ DifferentiableOn ℂ y s ∧
        (∀ τ ∈ s, Complex.sin (y τ / 2) ≠ 0 ∧ Complex.cos (y τ / 2) ≠ 0) ∧
        ∀ τ ∈ s, deriv (deriv y) τ = -V_trigComplex_deriv kInfSq kZeroSq γ δ τ (y τ)) := rfl

section
variable {kInfSq kZeroSq γ δ : ℂ} {y : ℂ → ℂ} {s : Set ℂ}

/-- Characterization of `IsTrigPainleveVComplexOn`. -/
@[simp, grind =]
lemma isTrigPainleveVComplexOn_iff : IsTrigPainleveVComplexOn kInfSq kZeroSq γ δ y s ↔
    IsOpen s ∧ DifferentiableOn ℂ y s ∧
      (∀ τ ∈ s, Complex.sin (y τ / 2) ≠ 0 ∧ Complex.cos (y τ / 2) ≠ 0) ∧
      ∀ τ ∈ s, deriv (deriv y) τ = -V_trigComplex_deriv kInfSq kZeroSq γ δ τ (y τ) := Iff.rfl
/-- Openness of the domain of a complex trigonometric $P_V$ solution. -/
theorem IsTrigPainleveVComplexOn.isOpen (hy : IsTrigPainleveVComplexOn kInfSq kZeroSq γ δ y s) :
    IsOpen s := hy.1
/-- Complex differentiability of a complex trigonometric $P_V$ solution on `s`. -/
theorem IsTrigPainleveVComplexOn.differentiableOn
    (hy : IsTrigPainleveVComplexOn kInfSq kZeroSq γ δ y s) : DifferentiableOn ℂ y s := hy.2.1
/-- Smoothness (`ContDiffOn ℂ ⊤`) of a complex trigonometric $P_V$ solution on `s`. -/
theorem IsTrigPainleveVComplexOn.contDiffOn
    (hy : IsTrigPainleveVComplexOn kInfSq kZeroSq γ δ y s) : ContDiffOn ℂ ⊤ y s :=
  hy.differentiableOn.contDiffOn hy.isOpen
/-- Non-vanishing of $\sin(y/2)$ and $\cos(y/2)$ for a complex trigonometric $P_V$ solution. -/
theorem IsTrigPainleveVComplexOn.sin_and_cos_ne_zero
    (hy : IsTrigPainleveVComplexOn kInfSq kZeroSq γ δ y s) {τ : ℂ} (hτ : τ ∈ s) :
    Complex.sin (y τ / 2) ≠ 0 ∧ Complex.cos (y τ / 2) ≠ 0 := hy.2.2.1 τ hτ
/-- Pointwise second-order differential identity for a complex trigonometric $P_V$ solution. -/
theorem IsTrigPainleveVComplexOn.deriv_deriv_eq
    (hy : IsTrigPainleveVComplexOn kInfSq kZeroSq γ δ y s) {τ : ℂ} (hτ : τ ∈ s) :
    deriv (deriv y) τ = -V_trigComplex_deriv kInfSq kZeroSq γ δ τ (y τ) := hy.2.2.2 τ hτ
end

private lemma complex_sinh_I_mul (z : ℂ) :
    Complex.sinh (Complex.I * z) = Complex.I * Complex.sin z := by
  rw [mul_comm, Complex.sinh_mul_I, mul_comm]

private lemma complex_cosh_I_mul (z : ℂ) :
    Complex.cosh (Complex.I * z) = Complex.cos z := by
  rw [mul_comm, Complex.cosh_mul_I]

/-- Pointwise relation $\coth^2(i y / 2) = -\cot^2(y / 2)$ in `ℂ`. -/
theorem coth_sq_I_mul_div_two (y : ℂ) :
    (Complex.cosh (Complex.I * y / 2) / Complex.sinh (Complex.I * y / 2)) ^ 2 =
      -(Complex.cos (y / 2) / Complex.sin (y / 2)) ^ 2 := by
  rw [mul_div_assoc, complex_cosh_I_mul, complex_sinh_I_mul]
  by_cases hs : Complex.sin (y / 2) = 0
  · simp [hs]
  · rw [div_pow, mul_pow, Complex.I_sq]; field_simp

/-- The transformation $y \mapsto i y$ negates the complex hyperbolic potential into the complex
trigonometric potential: $V_{\mathrm{hyp}}(\tau, i y) = -V_{\mathrm{trig}}(\tau, y)$. -/
theorem V_hypComplex_I_mul (kInfSq kZeroSq γ δ τ y : ℂ) :
    V_hypComplex kInfSq kZeroSq γ δ τ (Complex.I * y) =
      -V_trigComplex kInfSq kZeroSq γ δ τ y := by
  rw [V_hypComplex_def, V_trigComplex_def, mul_div_assoc, complex_sinh_I_mul,
    complex_cosh_I_mul, complex_cosh_I_mul, mul_pow, Complex.I_sq]; ring

/-- Derivative relation under $y \mapsto i y$:
$V_{\mathrm{hyp}}'(\tau, i y) = i V_{\mathrm{trig}}'(\tau, y)$. -/
theorem V_hypComplex_deriv_I_mul (kInfSq kZeroSq γ δ τ y : ℂ) :
    V_hypComplex_deriv kInfSq kZeroSq γ δ τ (Complex.I * y) =
      Complex.I * V_trigComplex_deriv kInfSq kZeroSq γ δ τ y := by
  rw [V_hypComplex_deriv_def, V_trigComplex_deriv_def]
  simp only [mul_div_assoc, complex_sinh_I_mul, complex_cosh_I_mul]
  by_cases hs : Complex.sin (y / 2) = 0
  · simp [hs]; ring
  · have hi3 : (Complex.I * Complex.sin (y / 2)) ^ 3 = -Complex.I * Complex.sin (y / 2) ^ 3 := by
      calc (Complex.I * Complex.sin (y / 2)) ^ 3
        _ = Complex.I ^ 2 * Complex.I * Complex.sin (y / 2) ^ 3 := by ring
        _ = -Complex.I * Complex.sin (y / 2) ^ 3 := by rw [Complex.I_sq]; ring
    rw [hi3]; generalize Complex.sin (y / 2) = s at hs ⊢; generalize Complex.cos (y / 2) = c
    field_simp; rw [← sub_eq_zero]; ring_nf; rw [Complex.I_sq]; ring

/-- **Complex $y \mapsto i y$ equivalence:** a holomorphic function `y : ℂ → ℂ` solves the
trigonometric form of $P_V$ on an open set `s ⊆ ℂ` iff $\tau \mapsto i y(\tau)$ solves
hyperbolic $P_V$ on `s`. -/
theorem isTrigPainleveVComplexOn_iff_isHyperbolicPainleveVComplexOn
    {kInfSq kZeroSq γ δ : ℂ} {y : ℂ → ℂ} {s : Set ℂ} :
    IsTrigPainleveVComplexOn kInfSq kZeroSq γ δ y s ↔
      IsHyperbolicPainleveVComplexOn kInfSq kZeroSq γ δ (fun τ ↦ Complex.I * y τ) s := by
  have hdiff : DifferentiableOn ℂ y s ↔ DifferentiableOn ℂ (fun τ ↦ Complex.I * y τ) s :=
    ⟨fun hy ↦ (differentiableOn_const Complex.I).mul hy, fun hz ↦
      ((differentiableOn_const (-Complex.I)).mul hz).congr fun τ _ ↦ by
        change y τ = -Complex.I * (Complex.I * y τ)
        rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]⟩
  have hnz : (∀ τ ∈ s, Complex.sin (y τ / 2) ≠ 0 ∧ Complex.cos (y τ / 2) ≠ 0) ↔
      (∀ τ ∈ s, Complex.sinh (Complex.I * y τ / 2) ≠ 0 ∧
        Complex.cosh (Complex.I * y τ / 2) ≠ 0) :=
    forall₂_congr fun τ _ ↦ by
      rw [mul_div_assoc, complex_sinh_I_mul, complex_cosh_I_mul]; simp [Complex.I_ne_zero]
  have hd2_rel : ∀ τ : ℂ,
      deriv (deriv (fun t ↦ Complex.I * y t)) τ = Complex.I * deriv (deriv y) τ := fun τ ↦ by
    rw [show deriv (fun t ↦ Complex.I * y t) = fun t ↦ Complex.I * deriv y t from
      deriv_const_mul_field' Complex.I]; exact congrFun (deriv_const_mul_field' Complex.I) τ
  refine ⟨fun hy ↦ ⟨hy.isOpen, hdiff.mp hy.differentiableOn, hnz.mp hy.2.2.1, fun τ hτ ↦ ?_⟩,
    fun hz ↦ ⟨hz.isOpen, hdiff.mpr hz.differentiableOn, hnz.mpr hz.2.2.1, fun τ hτ ↦ ?_⟩⟩
  · rw [hd2_rel τ, hy.deriv_deriv_eq hτ, V_hypComplex_deriv_I_mul]; ring
  · have hode := hz.deriv_deriv_eq hτ; rw [hd2_rel τ, V_hypComplex_deriv_I_mul] at hode
    exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination hode)

private lemma hasDerivAt_complex_coth_sq {z : ℂ} (hsinh : Complex.sinh (z / 2) ≠ 0) :
    HasDerivAt (fun x : ℂ ↦ (Complex.cosh (x / 2) / Complex.sinh (x / 2)) ^ 2)
      (-Complex.cosh (z / 2) / Complex.sinh (z / 2) ^ 3) z := by
  have hz2 : HasDerivAt (fun x : ℂ ↦ x / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
  convert (hz2.ccosh.fun_div hz2.csinh hsinh).fun_pow 2 using 1
  have hid := Complex.cosh_sq_sub_sinh_sq (z / 2)
  generalize Complex.sinh (z / 2) = S at hsinh hid ⊢; generalize Complex.cosh (z / 2) = C at hid ⊢
  norm_num; field_simp; linear_combination C * hid

private lemma hasDerivAt_complex_neg_cot_sq {z : ℂ} (hsin : Complex.sin (z / 2) ≠ 0) :
    HasDerivAt (fun x : ℂ ↦ -(Complex.cos (x / 2) / Complex.sin (x / 2)) ^ 2)
      (Complex.cos (z / 2) / Complex.sin (z / 2) ^ 3) z := by
  have hz2 : HasDerivAt (fun x : ℂ ↦ x / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
  convert ((hz2.ccos.fun_div hz2.csin hsin).fun_pow 2).fun_neg using 1
  have hid := Complex.sin_sq_add_cos_sq (z / 2)
  generalize Complex.sin (z / 2) = s at hsin hid ⊢; generalize Complex.cos (z / 2) = c at hid ⊢
  norm_num; field_simp; linear_combination -c * hid

private lemma modifiedPV_pullback_iff_complex {kInfSq kZeroSq γ δ : ℂ} {y : ℂ → ℂ}
    {s : Set ℂ} (φ φ' φ'' : ℂ → ℂ) (V' : ℂ → ℂ → ℂ) (hy_cont : ContinuousOn y s)
    (hφ_cd : ∀ τ ∈ s, ContDiffAt ℂ 2 φ (y τ) ∧ HasDerivAt φ (φ' (y τ)) (y τ) ∧ φ' (y τ) ≠ 0)
    (hdiff_fwd : IsOpen s → DifferentiableOn ℂ y s → DifferentiableOn ℂ (fun τ ↦ φ (y τ)) s)
    (hne : ∀ τ ∈ s, φ (y τ) ≠ 0 ∧ φ (y τ) ≠ 1)
    (hφ2 : IsOpen s → DifferentiableOn ℂ y s → ∀ {τ : ℂ}, τ ∈ s →
      HasDerivAt (fun t ↦ φ' (y t)) (φ'' (y τ) * deriv y τ) τ)
    (halg : ∀ τ ∈ s, φ' (y τ) * deriv (deriv y) τ + φ'' (y τ) * deriv y τ ^ 2 -
        modifiedPainleveVComplexRHS kInfSq kZeroSq γ δ τ (φ (y τ)) (φ' (y τ) * deriv y τ) =
      φ' (y τ) * (deriv (deriv y) τ + V' τ (y τ))) :
    IsModifiedPainleveVComplexOn kInfSq kZeroSq γ δ (fun τ ↦ φ (y τ)) s ↔
      (IsOpen s ∧ DifferentiableOn ℂ y s ∧ ∀ τ ∈ s, deriv (deriv y) τ = -V' τ (y τ)) := by
  have hrel : ∀ (hs : IsOpen s) (hy_diff_on : DifferentiableOn ℂ y s) {τ : ℂ}, τ ∈ s →
      deriv (deriv (fun t ↦ φ (y t))) τ -
          modifiedPainleveVComplexRHS kInfSq kZeroSq γ δ τ (φ (y τ))
            (deriv (fun t ↦ φ (y t)) τ) =
        φ' (y τ) * (deriv (deriv y) τ + V' τ (y τ)) := fun hs hy_diff_on τ hτ ↦ by
    have hy_diff : ∀ t ∈ s, DifferentiableAt ℂ y t := fun t ht ↦
      hy_diff_on.differentiableAt (hs.mem_nhds ht)
    have hyd_diff : DifferentiableAt ℂ (deriv y) τ :=
      (((hy_diff_on.contDiffOn hs : ContDiffOn ℂ ⊤ y s).deriv_of_isOpen hs le_top).contDiffAt
        (hs.mem_nhds hτ)).differentiableAt one_ne_zero
    have hd2 := deriv2_comp_chain φ φ' φ'' hs hy_diff hτ hyd_diff
      (fun t ht ↦ (hφ_cd t ht).2.1) (hφ2 hs hy_diff_on hτ)
    rw [hd2.1, hd2.2]; exact halg τ hτ
  constructor
  · intro hw
    have hy_diff := (contDiffOn_of_continuousOn_comp hw.isOpen hy_cont (hw.contDiffOn.of_le le_top)
      fun τ hτ ↦ ⟨(hφ_cd τ hτ).1, φ' (y τ), (hφ_cd τ hτ).2.1, (hφ_cd τ hτ).2.2⟩).differentiableOn
      (by norm_num)
    refine ⟨hw.isOpen, hy_diff, fun τ hτ ↦ ?_⟩
    have ha := hrel hw.isOpen hy_diff hτ; rw [hw.deriv_deriv_eq hτ, sub_self] at ha
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp ha.symm).resolve_left (hφ_cd τ hτ).2.2)
  · rintro ⟨hs, hy_diff, hode⟩
    refine ⟨hs, hdiff_fwd hs hy_diff, hne, fun τ hτ ↦ ?_⟩
    have ha := hrel hs hy_diff hτ; rw [hode τ hτ, neg_add_cancel, mul_zero] at ha
    exact sub_eq_zero.mp ha

/-- **Complex hyperbolic transformation equivalence:** assuming `y` is continuous on `s` and
satisfies $\sinh(y(\tau)/2) \neq 0$ and $\cosh(y(\tau)/2) \neq 0$ on `s`,
$w(\tau) = \coth^2(y(\tau)/2)$ solves complex modified $P_V$ on `s` iff $y$ solves complex
hyperbolic $P_V$ on `s`. -/
theorem isModifiedPainleveVComplexOn_coth_sq_iff_isHyperbolicPainleveVComplexOn
    {kInfSq kZeroSq γ δ : ℂ} {y : ℂ → ℂ} {s : Set ℂ} (hy_cont : ContinuousOn y s)
    (hhyp : ∀ τ ∈ s, Complex.sinh (y τ / 2) ≠ 0 ∧ Complex.cosh (y τ / 2) ≠ 0) :
    IsModifiedPainleveVComplexOn kInfSq kZeroSq γ δ
        (fun τ ↦ (Complex.cosh (y τ / 2) / Complex.sinh (y τ / 2)) ^ 2) s ↔
      IsHyperbolicPainleveVComplexOn kInfSq kZeroSq γ δ y s := by
  let φ : ℂ → ℂ := fun z ↦ (Complex.cosh (z / 2) / Complex.sinh (z / 2)) ^ 2
  let φ' : ℂ → ℂ := fun z ↦ -Complex.cosh (z / 2) / Complex.sinh (z / 2) ^ 3
  let φ'' : ℂ → ℂ := fun x ↦
    (3 * Complex.cosh (x / 2) ^ 2 - Complex.sinh (x / 2) ^ 2) / (2 * Complex.sinh (x / 2) ^ 4)
  have hmain := modifiedPV_pullback_iff_complex (kInfSq := kInfSq) (kZeroSq := kZeroSq) (γ := γ)
    (δ := δ) φ φ' φ'' (V_hypComplex_deriv kInfSq kZeroSq γ δ) hy_cont
    (fun τ hτ ↦ by
      obtain ⟨hs0, hc0⟩ := hhyp τ hτ
      have hcd2 : ContDiff ℂ 2 (fun z : ℂ ↦ z / 2) := contDiff_id.div_const 2
      exact ⟨((Complex.contDiff_cosh.comp hcd2).contDiffAt.div
        (Complex.contDiff_sinh.comp hcd2).contDiffAt hs0).pow 2, hasDerivAt_complex_coth_sq hs0,
        div_ne_zero (neg_ne_zero.mpr hc0) (pow_ne_zero 3 hs0)⟩)
    (fun hs hy_diff τ hτ ↦ ((hasDerivAt_complex_coth_sq (hhyp τ hτ).1).differentiableAt.comp τ
      (hy_diff.differentiableAt (hs.mem_nhds hτ))).differentiableWithinAt)
    (fun τ hτ ↦ coth_sq_ne_zero_and_ne_one (hhyp τ hτ).1 (hhyp τ hτ).2
      (Complex.cosh_sq_sub_sinh_sq _))
    (fun hs hy_diff_on τ hτ ↦ by
      have hy2 := (hy_diff_on.differentiableAt (hs.mem_nhds hτ)).hasDerivAt.div_const 2
      have hs0 := (hhyp τ hτ).1
      convert hy2.ccosh.fun_neg.fun_div (hy2.csinh.fun_pow 3) (pow_ne_zero 3 hs0) using 1
      dsimp only [φ'']; generalize Complex.sinh (y τ / 2) = S at hs0 ⊢
      generalize Complex.cosh (y τ / 2) = C; field_simp; ring)
    (fun τ hτ ↦ by
      dsimp only [φ, φ', φ'']; rw [modifiedPainleveVComplexRHS_def, V_hypComplex_deriv_def,
        show Complex.sinh (y τ) = 2 * Complex.sinh (y τ / 2) * Complex.cosh (y τ / 2) by
          simpa [two_mul] using Complex.sinh_two_mul (y τ / 2),
        show Complex.cosh (y τ) = Complex.cosh (y τ / 2) ^ 2 + Complex.sinh (y τ / 2) ^ 2 by
          simpa [two_mul, sq] using Complex.cosh_add (y τ / 2) (y τ / 2)]
      exact alg_coth_sq_ode (hhyp τ hτ).1 (hhyp τ hτ).2 (Complex.cosh_sq_sub_sinh_sq _))
  exact hmain.trans ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, hhyp, c⟩, fun ⟨a, b, _, c⟩ ↦ ⟨a, b, c⟩⟩

/-- **Complex trigonometric transformation equivalence:** assuming `y` is continuous on `s` and
satisfies $\sin(y(\tau)/2) \neq 0$ and $\cos(y(\tau)/2) \neq 0$ on `s`,
$w(\tau) = -\cot^2(y(\tau)/2)$ solves complex modified $P_V$ on `s` iff $y$ solves complex
trigonometric $P_V$ on `s`. -/
theorem isModifiedPainleveVComplexOn_neg_cot_sq_iff_isTrigPainleveVComplexOn
    {kInfSq kZeroSq γ δ : ℂ} {y : ℂ → ℂ} {s : Set ℂ} (hy_cont : ContinuousOn y s)
    (htrig : ∀ τ ∈ s, Complex.sin (y τ / 2) ≠ 0 ∧ Complex.cos (y τ / 2) ≠ 0) :
    IsModifiedPainleveVComplexOn kInfSq kZeroSq γ δ
        (fun τ ↦ -(Complex.cos (y τ / 2) / Complex.sin (y τ / 2)) ^ 2) s ↔
      IsTrigPainleveVComplexOn kInfSq kZeroSq γ δ y s := by
  let φ : ℂ → ℂ := fun z ↦ -(Complex.cos (z / 2) / Complex.sin (z / 2)) ^ 2
  let φ' : ℂ → ℂ := fun z ↦ Complex.cos (z / 2) / Complex.sin (z / 2) ^ 3
  let φ'' : ℂ → ℂ := fun x ↦
    -((Complex.sin (x / 2) ^ 2 + 3 * Complex.cos (x / 2) ^ 2) / (2 * Complex.sin (x / 2) ^ 4))
  have hmain := modifiedPV_pullback_iff_complex (kInfSq := kInfSq) (kZeroSq := kZeroSq) (γ := γ)
    (δ := δ) φ φ' φ'' (V_trigComplex_deriv kInfSq kZeroSq γ δ) hy_cont
    (fun τ hτ ↦ by
      obtain ⟨hs0, hc0⟩ := htrig τ hτ
      have hcd2 : ContDiff ℂ 2 (fun z : ℂ ↦ z / 2) := contDiff_id.div_const 2
      exact ⟨((Complex.contDiff_cos.comp hcd2).contDiffAt.div
        (Complex.contDiff_sin.comp hcd2).contDiffAt hs0).pow 2 |>.neg,
        hasDerivAt_complex_neg_cot_sq hs0, div_ne_zero hc0 (pow_ne_zero 3 hs0)⟩)
    (fun hs hy_diff τ hτ ↦ ((hasDerivAt_complex_neg_cot_sq (htrig τ hτ).1).differentiableAt.comp τ
      (hy_diff.differentiableAt (hs.mem_nhds hτ))).differentiableWithinAt)
    (fun τ hτ ↦ neg_cot_sq_ne_zero_and_ne_one (htrig τ hτ).1 (htrig τ hτ).2
      (Complex.sin_sq_add_cos_sq _))
    (fun hs hy_diff_on τ hτ ↦ by
      have hy2 := (hy_diff_on.differentiableAt (hs.mem_nhds hτ)).hasDerivAt.div_const 2
      have hs0 := (htrig τ hτ).1
      convert hy2.ccos.fun_div (hy2.csin.fun_pow 3) (pow_ne_zero 3 hs0) using 1
      dsimp only [φ'']; generalize Complex.sin (y τ / 2) = s at hs0 ⊢
      generalize Complex.cos (y τ / 2) = c; field_simp; ring)
    (fun τ hτ ↦ by
      dsimp only [φ, φ', φ'']; rw [modifiedPainleveVComplexRHS_def, V_trigComplex_deriv_def,
        show Complex.sin (y τ) = 2 * Complex.sin (y τ / 2) * Complex.cos (y τ / 2) by
          simpa [two_mul] using Complex.sin_two_mul (y τ / 2),
        show Complex.cos (y τ) = Complex.cos (y τ / 2) ^ 2 - Complex.sin (y τ / 2) ^ 2 by
          simpa [two_mul] using Complex.cos_two_mul' (y τ / 2)]
      have h := alg_neg_cot_sq_ode (kInfSq := kInfSq) (kZeroSq := kZeroSq) (γ := γ) (δ := δ)
        (E := Complex.exp τ) (E2 := Complex.exp (2 * τ)) (y' := deriv y τ)
        (y'' := deriv (deriv y) τ) (htrig τ hτ).1 (htrig τ hτ).2 (Complex.sin_sq_add_cos_sq _)
      dsimp only at h; rw [← h]; ring)
  exact hmain.trans ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, htrig, c⟩, fun ⟨a, b, _, c⟩ ↦ ⟨a, b, c⟩⟩

/-! ### 4. Discrete Inversion Symmetry `w ↦ 1 / w` and `y ↦ π - y` -/

private lemma inv_ode_deriv2 {w : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hw_cd : ContDiffOn ℝ 2 w s) (hw_ne : ∀ x ∈ s, w x ≠ 0) {x : ℝ} (hx : x ∈ s) :
    deriv (deriv (fun t ↦ (w t)⁻¹)) x =
      -(w x ^ 2)⁻¹ * deriv (deriv w) x + 2 / w x ^ 3 * deriv w x ^ 2 ∧
      deriv (fun t ↦ (w t)⁻¹) x = -(w x ^ 2)⁻¹ * deriv w x := by
  have hw_diff : ∀ t ∈ s, DifferentiableAt ℝ w t := fun t ht ↦
    (hw_cd.contDiffAt (hs.mem_nhds ht)).differentiableAt (by norm_num)
  have hwd_diff : DifferentiableAt ℝ (deriv w) x :=
    ((hw_cd.deriv_of_isOpen hs (by norm_num)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hder1 : ∀ t ∈ s, HasDerivAt (fun z ↦ (w z)⁻¹) (-(w t ^ 2)⁻¹ * deriv w t) t := fun t ht ↦
    ((hw_diff t ht).hasDerivAt.fun_inv (hw_ne t ht)).congr_deriv (by ring)
  have hcoeff : HasDerivAt (fun t ↦ -(w t ^ 2)⁻¹) (2 / w x ^ 3 * deriv w x) x := by
    convert (((hw_diff x hx).hasDerivAt.fun_pow 2).fun_inv
      (pow_ne_zero 2 (hw_ne x hx))).fun_neg using 1
    have hwx := hw_ne x hx; norm_num; field_simp
  refine ⟨?_, (hder1 x hx).deriv⟩
  rw [((hcoeff.fun_mul hwd_diff.hasDerivAt).congr_of_eventuallyEq
    (eventuallyEq_of_mem (hs.mem_nhds hx) fun t ht ↦ (hder1 t ht).deriv)).deriv]; ring

/-- **Discrete inversion symmetry for $P_V$ (`w ↦ 1 / w`):** `fun ζ ↦ (w ζ)⁻¹` solves
$P_V(-\beta, -\alpha, -\gamma, \delta)$ on `s` if and only if `w` solves
$P_V(\alpha, \beta, \gamma, \delta)$ on `s`. -/
theorem isPainleveVOn_inv_iff {α β γ δ : ℝ} {w : ℝ → ℝ} {s : Set ℝ} :
    IsPainleveVOn (-β) (-α) (-γ) δ (fun ζ ↦ (w ζ)⁻¹) s ↔ IsPainleveVOn α β γ δ w s := by
  have h_fwd : ∀ {a b c d : ℝ} {u : ℝ → ℝ},
      IsPainleveVOn a b c d u s → IsPainleveVOn (-b) (-a) (-c) d (fun ζ ↦ (u ζ)⁻¹) s := by
    intro a b c d u hu
    refine ⟨hu.isOpen, hu.contDiffOn.inv fun ζ hζ ↦ hu.val_ne_zero hζ, fun ζ hζ ↦
      ⟨hu.ne_zero hζ, by simp [inv_eq_one, hu.val_ne_zero hζ, hu.val_ne_one hζ]⟩, fun ζ hζ ↦ ?_⟩
    obtain ⟨hd2, hd1⟩ := inv_ode_deriv2 hu.isOpen hu.contDiffOn (fun _ hz ↦ hu.val_ne_zero hz) hζ
    have hζ0 := hu.ne_zero hζ; have hw0 := hu.val_ne_zero hζ; have hw1 := hu.val_ne_one hζ
    have hwinv1 : (u ζ)⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (by simp [inv_eq_one, hw1])
    have hw1_sub : u ζ - 1 ≠ 0 := sub_ne_zero.mpr hw1
    rw [hd2, hd1, hu.deriv_deriv_eq hζ, painleveVRHS_def, painleveVRHS_def]; field_simp; ring
  refine ⟨fun hinv ↦ ?_, h_fwd⟩
  have h2 := h_fwd hinv; rw [neg_neg, neg_neg, neg_neg] at h2; exact h2.congr (fun _ _ ↦ inv_inv _)

/-- **Discrete inversion symmetry for modified $P_V$ (`w ↦ 1 / w`):** `fun τ ↦ (w τ)⁻¹` solves
modified $P_V$ with parameters `(kZeroSq, kInfSq, -γ, δ)` on `s` if and only if `w` solves
modified $P_V$ with parameters `(kInfSq, kZeroSq, γ, δ)` on `s`. -/
theorem isModifiedPainleveVOn_inv_iff {kInfSq kZeroSq γ δ : ℝ} {w : ℝ → ℝ} {s : Set ℝ} :
    IsModifiedPainleveVOn kZeroSq kInfSq (-γ) δ (fun τ ↦ (w τ)⁻¹) s ↔
      IsModifiedPainleveVOn kInfSq kZeroSq γ δ w s := by
  have h_fwd : ∀ {ki kz g d : ℝ} {u : ℝ → ℝ}, IsModifiedPainleveVOn ki kz g d u s →
      IsModifiedPainleveVOn kz ki (-g) d (fun τ ↦ (u τ)⁻¹) s := by
    intro ki kz g d u hu
    refine ⟨hu.isOpen, hu.contDiffOn.inv fun τ hτ ↦ hu.val_ne_zero hτ, fun τ hτ ↦ by
      simp [inv_eq_one, hu.val_ne_zero hτ, hu.val_ne_one hτ], fun τ hτ ↦ ?_⟩
    obtain ⟨hd2, hd1⟩ := inv_ode_deriv2 hu.isOpen hu.contDiffOn (fun _ ht ↦ hu.val_ne_zero ht) hτ
    have hw0 := hu.val_ne_zero hτ; have hw1 := hu.val_ne_one hτ
    have hwinv1 : (u τ)⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (by simp [inv_eq_one, hw1])
    have hw1_sub : u τ - 1 ≠ 0 := sub_ne_zero.mpr hw1
    rw [hd2, hd1, hu.deriv_deriv_eq hτ, modifiedPainleveVRHS_def, modifiedPainleveVRHS_def]
    field_simp; ring
  refine ⟨fun hinv ↦ ?_, h_fwd⟩
  have h2 := h_fwd hinv; rw [neg_neg] at h2; exact h2.congr (fun _ _ ↦ inv_inv _)

/-- The discrete symmetry $w \mapsto 1/w$ preserves non-positivity of $(\kappa_\infty^2,
\kappa_0^2)$. -/
theorem nonpos_params_of_inv_symmetry {kInfSq kZeroSq : ℝ}
    (hk : kInfSq ≤ 0 ∧ kZeroSq ≤ 0) : kZeroSq ≤ 0 ∧ kInfSq ≤ 0 := ⟨hk.2, hk.1⟩

/-- **Discrete symmetry `y ↦ π - y` of trigonometric $P_V$:** `fun τ ↦ Real.pi - y τ` solves
trigonometric $P_V$ with `(kZeroSq, kInfSq, -γ, δ)` on `s` iff `y` solves trigonometric $P_V$
with `(kInfSq, kZeroSq, γ, δ)` on `s`. -/
theorem isTrigPainleveVOn_pi_sub_iff {kInfSq kZeroSq γ δ : ℝ} {y : ℝ → ℝ} {s : Set ℝ} :
    IsTrigPainleveVOn kZeroSq kInfSq (-γ) δ (fun τ ↦ Real.pi - y τ) s ↔
      IsTrigPainleveVOn kInfSq kZeroSq γ δ y s := by
  have h_fwd : ∀ {ki kz g d : ℝ} {u : ℝ → ℝ}, IsTrigPainleveVOn ki kz g d u s →
      IsTrigPainleveVOn kz ki (-g) d (fun τ ↦ Real.pi - u τ) s := by
    intro ki kz g d u hu
    refine ⟨hu.isOpen, contDiffOn_const.sub hu.contDiffOn, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
    · rw [show (Real.pi - u τ) / 2 = Real.pi / 2 - u τ / 2 by ring,
        Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
      exact ⟨hu.cos_half_ne_zero hτ, hu.sin_half_ne_zero hτ⟩
    · have hud_diff : DifferentiableAt ℝ (deriv u) τ :=
        ((hu.contDiffOn.deriv_of_isOpen hu.isOpen (by norm_num)).contDiffAt
          (hu.isOpen.mem_nhds hτ)).differentiableAt one_ne_zero
      have hdw_eq : deriv (fun t ↦ Real.pi - u t) =ᶠ[𝓝 τ] fun t ↦ -deriv u t :=
        eventuallyEq_of_mem (hu.isOpen.mem_nhds hτ) fun t ht ↦
          (((hu.contDiffOn.contDiffAt (hu.isOpen.mem_nhds ht)).differentiableAt
            (by norm_num)).hasDerivAt.const_sub Real.pi).deriv
      rw [(hud_diff.hasDerivAt.fun_neg.congr_of_eventuallyEq hdw_eq).deriv, hu.deriv_deriv_eq hτ,
        V_trig_deriv_def, V_trig_deriv_def, show (Real.pi - u τ) / 2 = Real.pi / 2 - u τ / 2 by
          ring, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, Real.sin_pi_sub, Real.cos_pi_sub]
      ring
  refine ⟨fun hsub ↦ ?_, h_fwd⟩
  have h2 := h_fwd hsub; rw [neg_neg] at h2; exact h2.congr (fun _ _ ↦ sub_sub_cancel _ _)

/-! ### 5. Seed Solution `w ≡ -1`, `y ≡ π / 2`, and Boundary Limits -/

private lemma two_distinct_mem_of_isOpen {s : Set ℝ} (hs : IsOpen s) (hne : s.Nonempty) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b := by
  obtain ⟨a, ha⟩ := hne; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs a ha
  refine ⟨a, ha, a + r / 2, hball ?_, by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith

/-- **Seed solution $w \equiv -1$ for $P_V$:** on any nonempty open set `s ⊆ ℝ` with `0 ∉ s`,
`fun _ ↦ -1` solves $P_V(\alpha, \beta, \gamma, \delta)$ iff $\alpha + \beta = 0$ and
$\gamma = 0$. -/
theorem isPainleveVOn_const_neg_one_iff {α β γ δ : ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hne : s.Nonempty) (h0 : 0 ∉ s) :
    IsPainleveVOn α β γ δ (fun _ ↦ -1) s ↔ α + β = 0 ∧ γ = 0 := by
  constructor
  · intro hw; obtain ⟨a, ha, b, hb, hab⟩ := two_distinct_mem_of_isOpen hs hne
    have h_eq : ∀ ζ ∈ s, 4 * (α + β) + γ * ζ = 0 := fun ζ hζ ↦ by
      have hode := hw.deriv_deriv_eq hζ; have hζ0 := hw.ne_zero hζ
      simp only [deriv_const', deriv_const, painleveVRHS_def] at hode
      have hcalc : (1 / (2 * (-1 : ℝ)) + 1 / (-1 - 1)) * 0 ^ 2 - 1 / ζ * 0 +
          (-1 - 1) ^ 2 / ζ ^ 2 * (α * -1 + β / -1) + γ * -1 / ζ +
          δ * -1 * (-1 + 1) / (-1 - 1) = -(4 * (α + β) + γ * ζ) / ζ ^ 2 := by field_simp; ring
      rw [← hode] at hcalc
      linarith [(div_eq_zero_iff.mp hcalc.symm).resolve_right (pow_ne_zero 2 hζ0)]
    have hγ : γ = 0 := (mul_eq_zero.mp (by linarith [h_eq a ha, h_eq b hb] :
      γ * (b - a) = 0)).resolve_right (sub_ne_zero.mpr hab.symm)
    subst hγ; exact ⟨by linarith [h_eq a ha], rfl⟩
  · rintro ⟨hαβ, rfl⟩
    refine ⟨hs, contDiffOn_const, fun ζ hζ ↦ ⟨fun h ↦ h0 (h ▸ hζ), by norm_num, by norm_num⟩,
      fun ζ hζ ↦ ?_⟩
    have hζ0 : ζ ≠ 0 := fun h ↦ h0 (h ▸ hζ); have hβ : β = -α := by linarith
    simp only [deriv_const', deriv_const, painleveVRHS_def, hβ]; field_simp; ring

/-- **Seed solution $w \equiv -1$ for modified $P_V$:** on any nonempty open set `s ⊆ ℝ`,
`fun _ ↦ -1` solves modified $P_V(\kappa_\infty^2, \kappa_0^2, \gamma, \delta)$ iff
$\kappa_\infty^2 = \kappa_0^2$ and $\gamma = 0$. -/
theorem isModifiedPainleveVOn_const_neg_one_iff {kInfSq kZeroSq γ δ : ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hne : s.Nonempty) :
    IsModifiedPainleveVOn kInfSq kZeroSq γ δ (fun _ ↦ -1) s ↔ kInfSq = kZeroSq ∧ γ = 0 := by
  constructor
  · intro hw; obtain ⟨a, ha, b, hb, hab⟩ := two_distinct_mem_of_isOpen hs hne
    have h_eq : ∀ τ ∈ s, 2 * (kZeroSq - kInfSq) - γ * Real.exp τ = 0 := fun τ hτ ↦ by
      have hode := hw.deriv_deriv_eq hτ
      simp only [deriv_const', deriv_const, modifiedPainleveVRHS_def] at hode
      norm_num at hode; linarith
    have hγ : γ = 0 := (mul_eq_zero.mp (by linarith [h_eq a ha, h_eq b hb] :
      γ * (Real.exp b - Real.exp a) = 0)).resolve_right
      (sub_ne_zero.mpr fun h ↦ hab (Real.exp_injective h).symm)
    subst hγ; exact ⟨by linarith [h_eq a ha], rfl⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨hs, contDiffOn_const, fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun _ _ ↦ ?_⟩
    simp only [deriv_const', deriv_const, modifiedPainleveVRHS_def]; ring

/-- **Seed solution $y \equiv \pi / 2$ for trigonometric $P_V$:** on any nonempty open set
`s ⊆ ℝ`, `fun _ ↦ Real.pi / 2` solves trigonometric
$P_V(\kappa_\infty^2, \kappa_0^2, \gamma, \delta)$ iff $\kappa_\infty^2 = \kappa_0^2$ and
$\gamma = 0$. -/
theorem isTrigPainleveVOn_const_pi_div_two_iff {kInfSq kZeroSq γ δ : ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hne : s.Nonempty) :
    IsTrigPainleveVOn kInfSq kZeroSq γ δ (fun _ ↦ Real.pi / 2) s ↔
      kInfSq = kZeroSq ∧ γ = 0 := by
  have h4 : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  have htrig : ∀ τ ∈ s, Real.sin (Real.pi / 2 / 2) ≠ 0 ∧ Real.cos (Real.pi / 2 / 2) ≠ 0 :=
    fun _ _ ↦ by
      rw [h4, Real.sin_pi_div_four, Real.cos_pi_div_four]; exact ⟨by positivity, by positivity⟩
  have heq : (fun τ : ℝ ↦ -(Real.cos (Real.pi / 2 / 2) / Real.sin (Real.pi / 2 / 2)) ^ 2) =
      fun _ ↦ -1 := by
    ext _; rw [h4, Real.sin_pi_div_four, Real.cos_pi_div_four, div_self (by positivity), one_pow]
  rw [← isModifiedPainleveVOn_neg_cot_sq_iff_isTrigPainleveVOn continuousOn_const htrig, heq]
  exact isModifiedPainleveVOn_const_neg_one_iff hs hne

/-- As $\theta \to 0^+$, $\cot^2(\theta / 2) \to +\infty$. -/
theorem tendsto_cot_sq_atTop :
    Tendsto (fun θ : ℝ ↦ (Real.cos (θ / 2) / Real.sin (θ / 2)) ^ 2) (𝓝[>] 0) atTop := by
  have h_half : Tendsto (fun θ : ℝ ↦ θ / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_id.div_const 2).continuousAt).tendsto.mono_left nhdsWithin_le_nhds |>.trans
        (by norm_num)) (eventually_nhdsWithin_of_forall fun _ hθ ↦ div_pos hθ two_pos)
  have h_sin_gt : Tendsto Real.sin (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans
        (by rw [Real.sin_zero]))
      (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos), self_mem_nhdsWithin] with
            x hpi hx; exact Real.sin_pos_of_pos_of_lt_pi hx hpi)
  have h_cos : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) :=
    Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans
      (by rw [Real.cos_zero])
  have h_inv : Tendsto (fun u : ℝ ↦ (Real.sin u)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp h_sin_gt
  have h_cot : Tendsto (fun u : ℝ ↦ Real.cos u / Real.sin u) (𝓝[>] 0) atTop :=
    (h_cos.pos_mul_atTop zero_lt_one h_inv).congr fun u ↦ (div_eq_mul_inv _ _).symm
  exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (h_cot.comp h_half)

/-- As $\theta \to 0^+$, $w = -\cot^2(\theta / 2) \to -\infty$. -/
theorem tendsto_neg_cot_sq_atBot :
    Tendsto (fun θ : ℝ ↦ -(Real.cos (θ / 2) / Real.sin (θ / 2)) ^ 2) (𝓝[>] 0) atBot :=
  tendsto_neg_atTop_atBot.comp tendsto_cot_sq_atTop

/-- As $\theta \to \pi$, $w = -\cot^2(\theta / 2) \to 0$. -/
theorem tendsto_neg_cot_sq_pi :
    Tendsto (fun θ : ℝ ↦ -(Real.cos (θ / 2) / Real.sin (θ / 2)) ^ 2) (𝓝 Real.pi) (𝓝 0) := by
  have hs1 : Real.sin (Real.pi / 2) ≠ 0 := by rw [Real.sin_pi_div_two]; exact one_ne_zero
  have hc : ContinuousAt (fun θ : ℝ ↦ -(Real.cos (θ / 2) / Real.sin (θ / 2)) ^ 2) Real.pi :=
    (((Real.continuous_cos.comp (continuous_id.div_const 2)).continuousAt.div
      (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousAt hs1).pow 2).neg
  have hval : -(Real.cos (Real.pi / 2) / Real.sin (Real.pi / 2)) ^ 2 = 0 := by
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_div, sq, zero_mul, neg_zero]
  exact hval ▸ hc.tendsto

/-- As $y \to 0$ ($y \neq 0$), $\coth^2(y / 2) \to +\infty$. -/
theorem tendsto_coth_sq_atTop :
    Tendsto (fun y : ℝ ↦ (Real.cosh (y / 2) / Real.sinh (y / 2)) ^ 2) (𝓝[≠] 0) atTop := by
  have h_half : Tendsto (fun y : ℝ ↦ y / 2) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_id.div_const 2).continuousAt).tendsto.mono_left nhdsWithin_le_nhds |>.trans
        (by norm_num)) (eventually_nhdsWithin_of_forall fun _ hy ↦ div_ne_zero hy two_ne_zero)
  have h_sinh_sq : Tendsto (fun u : ℝ ↦ Real.sinh u ^ 2) (𝓝[≠] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Real.continuous_sinh.fun_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans
        (by simp [Real.sinh_zero]))
      (eventually_nhdsWithin_of_forall fun _ hu ↦
        sq_pos_of_ne_zero (fun h ↦ hu (Real.sinh_injective (h.trans Real.sinh_zero.symm))))
  have h_cosh_sq : Tendsto (fun u : ℝ ↦ Real.cosh u ^ 2) (𝓝[≠] 0) (𝓝 1) :=
    (Real.continuous_cosh.fun_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans
      (by simp [Real.cosh_zero])
  have h_inv : Tendsto (fun u : ℝ ↦ (Real.sinh u ^ 2)⁻¹) (𝓝[≠] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp h_sinh_sq
  have h_sq : Tendsto (fun u : ℝ ↦ (Real.cosh u / Real.sinh u) ^ 2) (𝓝[≠] 0) atTop :=
    (h_cosh_sq.pos_mul_atTop zero_lt_one h_inv).congr fun u ↦ by rw [div_pow, div_eq_mul_inv]
  exact h_sq.comp h_half

/-- As $y \to +\infty$, $\coth^2(y / 2) \to 1$. -/
theorem tendsto_coth_sq_one :
    Tendsto (fun y : ℝ ↦ (Real.cosh (y / 2) / Real.sinh (y / 2)) ^ 2) atTop (𝓝 1) := by
  have h_half : Tendsto (fun y : ℝ ↦ y / 2) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun y hy ↦ by linarith⟩
  have h_sinh_top : Tendsto Real.sinh atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨Real.log (2 * (max 0 b + 1) + 1), fun u hu ↦ ?_⟩
    have h1 : 1 ≤ 2 * (max 0 b + 1) + 1 := by linarith [le_max_left 0 b]
    have hu0 : 0 ≤ u := le_trans (Real.log_nonneg h1) hu
    have hexp_u : 2 * (max 0 b + 1) + 1 ≤ Real.exp u := by
      have := Real.exp_le_exp.mpr hu; rwa [Real.exp_log (by linarith)] at this
    have hexp_neg : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0)
    rw [Real.sinh_eq]; linarith [le_max_right 0 b]
  have h_inv_sq : Tendsto (fun u : ℝ ↦ (Real.sinh u ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h_sinh_top)
  have hev : (fun u : ℝ ↦ (Real.cosh u / Real.sinh u) ^ 2) =ᶠ[atTop]
      fun u ↦ 1 + (Real.sinh u ^ 2)⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hs : Real.sinh u ≠ 0 := fun h ↦ hu.ne' (Real.sinh_injective (h.trans Real.sinh_zero.symm))
    have hid := Real.cosh_sq_sub_sinh_sq u; field_simp; linarith
  have hadd : Tendsto (fun u : ℝ ↦ (1 : ℝ) + (Real.sinh u ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add h_inv_sq
  exact (hadd.congr' hev.symm).comp h_half

/-! ### 6. Concrete Real and Complex Witnesses -/

/-- Concrete real seed witness for $P_V$ on $(0, \infty)$ with $\alpha = -1/2$, $\beta = 1/2$,
$\gamma = 0$, $\delta = 1$. -/
theorem isPainleveVOn_const_neg_one_Ioi : IsPainleveVOn (-1 / 2) (1 / 2) 0 1 (fun _ ↦ -1) (Ioi 0) :=
  (isPainleveVOn_const_neg_one_iff isOpen_Ioi ⟨1, zero_lt_one⟩ (by simp)).mpr ⟨by norm_num, rfl⟩
/-- Concrete real seed witness for modified $P_V$ on $\mathbb{R}$ with
$\kappa_\infty^2 = \kappa_0^2 = -1$, $\gamma = 0$, $\delta = 1$. -/
theorem isModifiedPainleveVOn_const_neg_one_univ :
    IsModifiedPainleveVOn (-1) (-1) 0 1 (fun _ ↦ -1) univ :=
  (isModifiedPainleveVOn_const_neg_one_iff isOpen_univ ⟨0, mem_univ _⟩).mpr ⟨rfl, rfl⟩
/-- Concrete real seed witness for trigonometric $P_V$ on $\mathbb{R}$ with
$\kappa_\infty^2 = \kappa_0^2 = -1$, $\gamma = 0$, $\delta = 1$. -/
theorem isTrigPainleveVOn_const_pi_div_two_univ :
    IsTrigPainleveVOn (-1) (-1) 0 1 (fun _ ↦ Real.pi / 2) univ :=
  (isTrigPainleveVOn_const_pi_div_two_iff isOpen_univ ⟨0, mem_univ _⟩).mpr ⟨rfl, rfl⟩
/-- Non-constant free-motion witness for trigonometric $P_V$ on $(0, \pi)$ with zero parameters:
$y(\tau) = \tau$. -/
theorem isTrigPainleveVOn_id_free_Ioo : IsTrigPainleveVOn 0 0 0 0 id (Ioo 0 Real.pi) := by
  refine ⟨isOpen_Ioo, contDiffOn_id, fun τ hτ ↦ ?_, fun τ _ ↦ by simp [V_trig_deriv_def]⟩
  have hpos := half_pos hτ.1; have hlt := div_lt_div_of_pos_right hτ.2 two_pos
  exact ⟨(Real.sin_pos_of_pos_of_lt_pi hpos (hlt.trans (half_lt_self Real.pi_pos))).ne',
    (Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans hpos, hlt⟩).ne'⟩
/-- Non-constant free-motion witness for modified $P_V$ on $(0, \pi)$ with zero parameters:
$w(\tau) = -\cot^2(\tau / 2)$. -/
theorem isModifiedPainleveVOn_neg_cot_sq_id_free_Ioo : IsModifiedPainleveVOn 0 0 0 0
    (fun τ ↦ -(Real.cos (τ / 2) / Real.sin (τ / 2)) ^ 2) (Ioo 0 Real.pi) :=
  isTrigPainleveVOn_id_free_Ioo.isModifiedPainleveVOn_neg_cot_sq
/-- Non-constant free-motion witness for hyperbolic $P_V$ on $(0, \infty)$ with zero parameters:
$y(\tau) = \tau$. -/
theorem isHyperbolicPainleveVOn_id_free_Ioi : IsHyperbolicPainleveVOn 0 0 0 0 id (Ioi 0) :=
  ⟨isOpen_Ioi, contDiffOn_id, fun τ hτ h ↦
    (half_pos hτ).ne' (Real.sinh_injective (h.trans Real.sinh_zero.symm)),
    fun τ _ ↦ by simp [V_hyp_deriv_def]⟩
/-- Non-constant free-motion witness for standard $P_V$ on $(1, e^\pi)$ with zero parameters:
$w(\zeta) = -\cot^2((\log \zeta) / 2)$. -/
theorem isPainleveVOn_neg_cot_sq_log_free_Ioo : IsPainleveVOn 0 0 0 0
    (fun ζ ↦ -(Real.cos (Real.log ζ / 2) / Real.sin (Real.log ζ / 2)) ^ 2)
    (Ioo 1 (Real.exp Real.pi)) := by
  have h_eq := isModifiedPainleveVOn_iff_isPainleveVOn.mp
    isModifiedPainleveVOn_neg_cot_sq_id_free_Ioo
  rw [show (0 : ℝ) / 2 = 0 by ring, show -(0 : ℝ) / 2 = 0 by ring] at h_eq
  have himg : Real.exp '' Ioo 0 Real.pi = Ioo 1 (Real.exp Real.pi) := by
    ext ζ; exact ⟨by rintro ⟨τ, hτ, rfl⟩; exact ⟨Real.one_lt_exp_iff.mpr hτ.1,
      Real.exp_lt_exp.mpr hτ.2⟩, fun hζ ↦ by
      have hpos := lt_trans zero_lt_one hζ.1
      exact ⟨Real.log ζ, ⟨Real.log_pos hζ.1,
        (Real.log_lt_iff_lt_exp hpos).mpr hζ.2⟩, Real.exp_log hpos⟩⟩
  rwa [himg] at h_eq
/-- Concrete complex holomorphic witness for trigonometric $P_V$ on `ℂ`: $y \equiv \pi / 2$
with $\kappa_\infty^2 = \kappa_0^2 = -1$, $\gamma = 0$, $\delta = 1$. -/
theorem isTrigPainleveVComplexOn_const_pi_div_two_univ :
    IsTrigPainleveVComplexOn (-1) (-1) 0 1 (fun _ ↦ ((Real.pi / 2 : ℝ) : ℂ)) univ := by
  have hcast : ((Real.pi / 2 : ℝ) : ℂ) / 2 = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; ring
  refine ⟨isOpen_univ, differentiableOn_const _, fun _ _ ↦ ⟨?_, ?_⟩, fun τ _ ↦ ?_⟩
  · rw [hcast, ← Complex.ofReal_sin, Real.sin_pi_div_four, Complex.ofReal_ne_zero]; positivity
  · rw [hcast, ← Complex.ofReal_cos, Real.cos_pi_div_four, Complex.ofReal_ne_zero]; positivity
  · simp only [deriv_const', deriv_const, V_trigComplex_deriv_def, zero_mul]
    rw [hcast, ← Complex.ofReal_sin, ← Complex.ofReal_cos, Real.sin_pi_div_four,
      Real.cos_pi_div_four]; norm_num
/-- Concrete complex holomorphic witness for hyperbolic $P_V$ on `ℂ` via $y \mapsto i y$:
$y \equiv i \pi / 2$ with $\kappa_\infty^2 = \kappa_0^2 = -1$, $\gamma = 0$, $\delta = 1$. -/
theorem isHyperbolicPainleveVComplexOn_const_I_mul_pi_div_two_univ :
    IsHyperbolicPainleveVComplexOn (-1) (-1) 0 1
      (fun _ ↦ Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) univ :=
  isTrigPainleveVComplexOn_iff_isHyperbolicPainleveVComplexOn.mp
    isTrigPainleveVComplexOn_const_pi_div_two_univ

end Papers.arxiv_2310_05533
