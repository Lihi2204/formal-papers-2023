module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir A. Dorodnitsyn, Roman V. Kozlov,
   Sergey V. Meleshko, "Lagrangian formalism and Noether-type theorems for second-order delay
   ODEs", arXiv:2302.05589 (arXiv:2302.05589v1), https://arxiv.org/abs/2302.05589v1, DOI:
   https://doi.org/10.1088/1751-8121/ace5f6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05589.DelayJets

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Delay Jet Calculus, Shift Uniformity, Symmetry Criteria, and Variational Operators

First-order delay Lagrangians `L(t, t⁻, u, u⁻, u̇, u̇⁻)`, symmetric 3-point 1-jets, shift
operators `S₊, S₋`, delay-interval uniformity, prolonged symmetry criteria, Hermite cubic
jet-realizability, and curve/jet variational and Noether operators
for `arXiv:2302.05589v1` under standard Lean axioms.

## Main declarations

- **Delay 1-jets and 3-point 1-jets**: `lagPartialT`, `lagPartialTm`, `lagPartialU`,
  `lagPartialUm`, `lagPartialV`, `lagPartialVm`, `fderiv_delayLag_eq`, `delayJet1`,
  `delayTotalDerivCurr`, `delayTotalDerivMinus`, `delayTotalDeriv`, `hasDerivAt_comp_delayJet1`,
  `exists_contDiff_delayJet1`, `triJet1`, `triTotalDerivMinus`, `triTotalDerivCurr`,
  `triTotalDerivPlus`, `triTotalDerivBar`, `hasDerivAt_comp_triJet1`.
- **Shift operators, uniformity, and symmetry criteria**: `shiftPlus`, `shiftMinus`,
  `shiftPlus_shiftMinus_sub_eq`, `IsDelayUniform`, `IsDelayUniform.xi_eq`,
  `isDelayUniform_iff_curve_regular`, `PlanarVectorField.prolongDelayLag`,
  `PlanarVectorField.delayLagInvarianceExpr`, `PlanarVectorField.IsDelayLagInvariant`,
  `PlanarVectorField.prolongTwoDelayRhs`, `PlanarVectorField.prolongTwoDelayResidual`,
  `PlanarVectorField.IsTwoDelayDodeSymmetry`,
  `PlanarVectorField.isTwoDelayDodeSymmetry_iff_residual`.
- **Variational and Noether curve/jet operators**: `delayMomentumSum`, `delayMomentumSumJet`,
  `elsgoltsCurve`, `elsgoltsJet`, `elsgoltsCurve_eq_elsgoltsJet`, `horizCurve`, `horizJet`,
  `horizCurve_eq_horizJet`, `localExtremalCurve`, `localExtremalJet`,
  `localExtremalCurve_eq_localExtremalJet`, `delayNoetherCharge`, `delayNoetherChargeJet`,
  `delayDiffTerm`, `delayDiffTermJet`, `delayDiffTerm_shift_eq`.

## Source correspondence

All results are proved under standard Lean axioms. Read against
`main.tex` (`arXiv:2302.05589v1`):

- `\label{operator2}`: `PlanarVectorField.prolongDelayLag`,
  `PlanarVectorField.delayLagInvarianceExpr`.
- `\label{Regular}`, `\label{Regular2}`: `shiftPlus`, `shiftMinus`, `IsDelayUniform`,
  `shiftPlus_shiftMinus_sub_eq`, `isDelayUniform_iff_curve_regular`, `IsDelayUniform.xi_eq`.
- `\label{crit}`: `PlanarVectorField.prolongTwoDelayRhs`,
  `PlanarVectorField.prolongTwoDelayResidual`, `PlanarVectorField.IsTwoDelayDodeSymmetry`,
  `PlanarVectorField.isTwoDelayDodeSymmetry_iff_residual`.
- Shared curve and jet operators for `\label{Euler}`, `\label{differInt}`: `elsgoltsCurve`,
  `elsgoltsJet`, `horizCurve`, `horizJet`, `localExtremalCurve`, `localExtremalJet`,
  `triJet1`, `triTotalDerivBar`, `delayNoetherCharge`, `delayDiffTerm`, `delayDiffTerm_shift_eq`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Manifold Set Topology
open scoped ContDiff

namespace Papers.arxiv_2302_05589

/-! ### Private Fréchet-slice and `ContDiff` helpers -/
section PrivateHelpers

private theorem deriv_slice_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {γ : ℝ → E} {q e : E} {s : ℝ} (hF : DifferentiableAt ℝ F q)
    (hγ : HasDerivAt γ e s) (hq : γ s = q) :
    deriv (fun r ↦ F (γ r)) s = fderiv ℝ F q e :=
  (hF.hasFDerivAt.comp_hasDerivAt_of_eq s hγ hq.symm).deriv

private theorem contDiffAt_fderiv_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {q : E} {n : ℕ} (hF : ContDiffAt ℝ (n + 1 : ℕ) F q) (e : E) :
    ContDiffAt ℝ n (fun p ↦ fderiv ℝ F p e) q :=
  (hF.fderiv_right_succ).clm_apply contDiffAt_const

private theorem contDiff_fderiv_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {n : WithTop ℕ∞} (hF : ContDiff ℝ (n + 1) F) (e : E) :
    ContDiff ℝ n (fun p ↦ fderiv ℝ F p e) :=
  (hF.fderiv_right (le_refl (n + 1))).clm_apply contDiff_const

private theorem contDiffAt_partial_of_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {D : (E → ℝ) → E → ℝ} {q e : E} {n : ℕ}
    (eq_fd : ∀ {p : E}, DifferentiableAt ℝ F p → D F p = fderiv ℝ F p e)
    (hF : ContDiffAt ℝ (n + 1 : ℕ) F q) :
    ContDiffAt ℝ n (D F) q := by
  have h1 : ((n + 1 : ℕ) : WithTop ℕ∞) ≠ ∞ := by simp
  have h0 : ((n + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by norm_cast
  refine (contDiffAt_fderiv_dir hF e).congr_of_eventuallyEq ?_
  exact (hF.eventually h1).mono fun p hp ↦ eq_fd (hp.differentiableAt h0)

private theorem contDiff_partial_of_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {D : (E → ℝ) → E → ℝ} {e : E} {n : ℕ}
    (eq_fd : ∀ {p : E}, DifferentiableAt ℝ F p → D F p = fderiv ℝ F p e)
    (hF : ContDiff ℝ (n + 1 : ℕ) F) :
    ContDiff ℝ n (D F) := by
  have h0 : ((n + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by norm_cast
  have heq : D F = fun p ↦ fderiv ℝ F p e := funext fun p ↦ eq_fd (hF.differentiable h0 p)
  rw [heq]
  exact contDiff_fderiv_dir (n := (n : WithTop ℕ∞)) (by exact_mod_cast hF) e

end PrivateHelpers

/-! ### 1. Delay 1-jets and 3-point 1-jets -/

/-- Partial derivative `∂L / ∂t` of a delay Lagrangian `L(t, tm, u, um, v, vm)`. -/
noncomputable def lagPartialT (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let (t, tm, u, um, v, vm) := q
  deriv (fun s ↦ L (s, tm, u, um, v, vm)) t

/-- Partial derivative `∂L / ∂t⁻` of a delay Lagrangian `L(t, tm, u, um, v, vm)`. -/
noncomputable def lagPartialTm (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let (t, tm, u, um, v, vm) := q
  deriv (fun s ↦ L (t, s, u, um, v, vm)) tm

/-- Partial derivative `∂L / ∂u` of a delay Lagrangian `L(t, tm, u, um, v, vm)`. -/
noncomputable def lagPartialU (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let (t, tm, u, um, v, vm) := q
  deriv (fun s ↦ L (t, tm, s, um, v, vm)) u

/-- Partial derivative `∂L / ∂u⁻` of a delay Lagrangian `L(t, tm, u, um, v, vm)`. -/
noncomputable def lagPartialUm (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let (t, tm, u, um, v, vm) := q
  deriv (fun s ↦ L (t, tm, u, s, v, vm)) um

/-- Partial derivative `∂L / ∂u̇` of a delay Lagrangian `L(t, tm, u, um, v, vm)`. -/
noncomputable def lagPartialV (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let (t, tm, u, um, v, vm) := q
  deriv (fun s ↦ L (t, tm, u, um, s, vm)) v

/-- Partial derivative `∂L / ∂u̇⁻` of a delay Lagrangian `L(t, tm, u, um, v, vm)`. -/
noncomputable def lagPartialVm (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let (t, tm, u, um, v, vm) := q
  deriv (fun s ↦ L (t, tm, u, um, v, s)) vm

section LagPartialsAPI
variable (c : ℝ) (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)

lemma lagPartialT_def (t tm u um v vm : ℝ) :
    lagPartialT L (t, tm, u, um, v, vm) = deriv (fun s ↦ L (s, tm, u, um, v, vm)) t := rfl
lemma lagPartialTm_def (t tm u um v vm : ℝ) :
    lagPartialTm L (t, tm, u, um, v, vm) = deriv (fun s ↦ L (t, s, u, um, v, vm)) tm := rfl
lemma lagPartialU_def (t tm u um v vm : ℝ) :
    lagPartialU L (t, tm, u, um, v, vm) = deriv (fun s ↦ L (t, tm, s, um, v, vm)) u := rfl
lemma lagPartialUm_def (t tm u um v vm : ℝ) :
    lagPartialUm L (t, tm, u, um, v, vm) = deriv (fun s ↦ L (t, tm, u, s, v, vm)) um := rfl
lemma lagPartialV_def (t tm u um v vm : ℝ) :
    lagPartialV L (t, tm, u, um, v, vm) = deriv (fun s ↦ L (t, tm, u, um, s, vm)) v := rfl
lemma lagPartialVm_def (t tm u um v vm : ℝ) :
    lagPartialVm L (t, tm, u, um, v, vm) = deriv (fun s ↦ L (t, tm, u, um, v, s)) vm := rfl

@[simp] lemma lagPartialT_zero : lagPartialT 0 q = 0 := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; simp [lagPartialT_def]
@[simp] lemma lagPartialTm_zero : lagPartialTm 0 q = 0 := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; simp [lagPartialTm_def]
@[simp] lemma lagPartialU_zero : lagPartialU 0 q = 0 := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; simp [lagPartialU_def]
@[simp] lemma lagPartialUm_zero : lagPartialUm 0 q = 0 := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; simp [lagPartialUm_def]
@[simp] lemma lagPartialV_zero : lagPartialV 0 q = 0 := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; simp [lagPartialV_def]
@[simp] lemma lagPartialVm_zero : lagPartialVm 0 q = 0 := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; simp [lagPartialVm_def]

@[simp] lemma lagPartialT_const : lagPartialT (fun _ ↦ c) q = 0 := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; simp [lagPartialT_def]
@[simp] lemma lagPartialTm_const : lagPartialTm (fun _ ↦ c) q = 0 := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; simp [lagPartialTm_def]
@[simp] lemma lagPartialU_const : lagPartialU (fun _ ↦ c) q = 0 := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; simp [lagPartialU_def]
@[simp] lemma lagPartialUm_const : lagPartialUm (fun _ ↦ c) q = 0 := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; simp [lagPartialUm_def]
@[simp] lemma lagPartialV_const : lagPartialV (fun _ ↦ c) q = 0 := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; simp [lagPartialV_def]
@[simp] lemma lagPartialVm_const : lagPartialVm (fun _ ↦ c) q = 0 := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; simp [lagPartialVm_def]

@[simp] lemma lagPartialT_neg : lagPartialT (fun p ↦ -L p) q = -lagPartialT L q := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; exact deriv.neg
@[simp] lemma lagPartialTm_neg : lagPartialTm (fun p ↦ -L p) q = -lagPartialTm L q := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; exact deriv.neg
@[simp] lemma lagPartialU_neg : lagPartialU (fun p ↦ -L p) q = -lagPartialU L q := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; exact deriv.neg
@[simp] lemma lagPartialUm_neg : lagPartialUm (fun p ↦ -L p) q = -lagPartialUm L q := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; exact deriv.neg
@[simp] lemma lagPartialV_neg : lagPartialV (fun p ↦ -L p) q = -lagPartialV L q := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; exact deriv.neg
@[simp] lemma lagPartialVm_neg : lagPartialVm (fun p ↦ -L p) q = -lagPartialVm L q := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; exact deriv.neg

@[simp] lemma lagPartialT_smul : lagPartialT (fun p ↦ c * L p) q = c * lagPartialT L q := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; exact deriv_const_mul_field c
@[simp] lemma lagPartialTm_smul : lagPartialTm (fun p ↦ c * L p) q = c * lagPartialTm L q := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; exact deriv_const_mul_field c
@[simp] lemma lagPartialU_smul : lagPartialU (fun p ↦ c * L p) q = c * lagPartialU L q := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; exact deriv_const_mul_field c
@[simp] lemma lagPartialUm_smul : lagPartialUm (fun p ↦ c * L p) q = c * lagPartialUm L q := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; exact deriv_const_mul_field c
@[simp] lemma lagPartialV_smul : lagPartialV (fun p ↦ c * L p) q = c * lagPartialV L q := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; exact deriv_const_mul_field c
@[simp] lemma lagPartialVm_smul : lagPartialVm (fun p ↦ c * L p) q = c * lagPartialVm L q := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; exact deriv_const_mul_field c

end LagPartialsAPI

section LagPartialsDiff
variable {L L₁ L₂ : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ}

private lemma lagPartialT_eq_fderiv (hL : DifferentiableAt ℝ L q) :
    lagPartialT L q = fderiv ℝ L q (1, 0, 0, 0, 0, 0) := by
  rcases q with ⟨t, tm, u, um, v, vm⟩
  exact deriv_slice_eq_fderiv hL ((hasDerivAt_id t).prodMk (hasDerivAt_const t _)) rfl

private lemma lagPartialTm_eq_fderiv (hL : DifferentiableAt ℝ L q) :
    lagPartialTm L q = fderiv ℝ L q (0, 1, 0, 0, 0, 0) := by
  rcases q with ⟨t, tm, u, um, v, vm⟩
  exact deriv_slice_eq_fderiv hL
    ((hasDerivAt_const tm t).prodMk ((hasDerivAt_id tm).prodMk (hasDerivAt_const tm _))) rfl

private lemma lagPartialU_eq_fderiv (hL : DifferentiableAt ℝ L q) :
    lagPartialU L q = fderiv ℝ L q (0, 0, 1, 0, 0, 0) := by
  rcases q with ⟨t, tm, u, um, v, vm⟩
  exact deriv_slice_eq_fderiv hL
    ((hasDerivAt_const u _).prodMk ((hasDerivAt_const u _).prodMk
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u _)))) rfl

private lemma lagPartialUm_eq_fderiv (hL : DifferentiableAt ℝ L q) :
    lagPartialUm L q = fderiv ℝ L q (0, 0, 0, 1, 0, 0) := by
  rcases q with ⟨t, tm, u, um, v, vm⟩
  exact deriv_slice_eq_fderiv hL
    ((hasDerivAt_const um _).prodMk ((hasDerivAt_const um _).prodMk
      ((hasDerivAt_const um _).prodMk ((hasDerivAt_id um).prodMk (hasDerivAt_const um _))))) rfl

private lemma lagPartialV_eq_fderiv (hL : DifferentiableAt ℝ L q) :
    lagPartialV L q = fderiv ℝ L q (0, 0, 0, 0, 1, 0) := by
  rcases q with ⟨t, tm, u, um, v, vm⟩
  exact deriv_slice_eq_fderiv hL
    ((hasDerivAt_const v _).prodMk ((hasDerivAt_const v _).prodMk
      ((hasDerivAt_const v _).prodMk ((hasDerivAt_const v _).prodMk
        ((hasDerivAt_id v).prodMk (hasDerivAt_const v _)))))) rfl

private lemma lagPartialVm_eq_fderiv (hL : DifferentiableAt ℝ L q) :
    lagPartialVm L q = fderiv ℝ L q (0, 0, 0, 0, 0, 1) := by
  rcases q with ⟨t, tm, u, um, v, vm⟩
  exact deriv_slice_eq_fderiv hL
    ((hasDerivAt_const vm _).prodMk ((hasDerivAt_const vm _).prodMk
      ((hasDerivAt_const vm _).prodMk ((hasDerivAt_const vm _).prodMk
        ((hasDerivAt_const vm _).prodMk (hasDerivAt_id vm)))))) rfl

/-- Coordinate expansion of the Fréchet derivative of a differentiable delay Lagrangian `L : ℝ ×
ℝ × ℝ × ℝ × ℝ × ℝ → ℝ` at `q`. -/
theorem fderiv_delayLag_eq (hL : DifferentiableAt ℝ L q) (δt δtm δu δum δv δvm : ℝ) :
    fderiv ℝ L q (δt, δtm, δu, δum, δv, δvm) =
      lagPartialT L q * δt + lagPartialTm L q * δtm + lagPartialU L q * δu +
        lagPartialUm L q * δum + lagPartialV L q * δv + lagPartialVm L q * δvm := by
  have hd : (δt, δtm, δu, δum, δv, δvm) =
      δt • ((1 : ℝ), 0, 0, 0, 0, 0) + δtm • (0, (1 : ℝ), 0, 0, 0, 0) +
      δu • (0, 0, (1 : ℝ), 0, 0, 0) + δum • (0, 0, 0, (1 : ℝ), 0, 0) +
      δv • (0, 0, 0, 0, (1 : ℝ), 0) + δvm • (0, 0, 0, 0, 0, (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hd]
  rw [map_add, map_add, map_add, map_add, map_add,
    map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← lagPartialT_eq_fderiv hL, ← lagPartialTm_eq_fderiv hL, ← lagPartialU_eq_fderiv hL,
    ← lagPartialUm_eq_fderiv hL, ← lagPartialV_eq_fderiv hL, ← lagPartialVm_eq_fderiv hL]
  ring

lemma lagPartialT_add (h₁ : DifferentiableAt ℝ L₁ q) (h₂ : DifferentiableAt ℝ L₂ q) :
    lagPartialT (fun p ↦ L₁ p + L₂ p) q = lagPartialT L₁ q + lagPartialT L₂ q := by
  rw [lagPartialT_eq_fderiv (h₁.fun_add h₂), lagPartialT_eq_fderiv h₁,
    lagPartialT_eq_fderiv h₂, fderiv_fun_add h₁ h₂, add_apply]

lemma lagPartialTm_add (h₁ : DifferentiableAt ℝ L₁ q) (h₂ : DifferentiableAt ℝ L₂ q) :
    lagPartialTm (fun p ↦ L₁ p + L₂ p) q = lagPartialTm L₁ q + lagPartialTm L₂ q := by
  rw [lagPartialTm_eq_fderiv (h₁.fun_add h₂), lagPartialTm_eq_fderiv h₁,
    lagPartialTm_eq_fderiv h₂, fderiv_fun_add h₁ h₂, add_apply]

lemma lagPartialU_add (h₁ : DifferentiableAt ℝ L₁ q) (h₂ : DifferentiableAt ℝ L₂ q) :
    lagPartialU (fun p ↦ L₁ p + L₂ p) q = lagPartialU L₁ q + lagPartialU L₂ q := by
  rw [lagPartialU_eq_fderiv (h₁.fun_add h₂), lagPartialU_eq_fderiv h₁,
    lagPartialU_eq_fderiv h₂, fderiv_fun_add h₁ h₂, add_apply]

lemma lagPartialUm_add (h₁ : DifferentiableAt ℝ L₁ q) (h₂ : DifferentiableAt ℝ L₂ q) :
    lagPartialUm (fun p ↦ L₁ p + L₂ p) q = lagPartialUm L₁ q + lagPartialUm L₂ q := by
  rw [lagPartialUm_eq_fderiv (h₁.fun_add h₂), lagPartialUm_eq_fderiv h₁,
    lagPartialUm_eq_fderiv h₂, fderiv_fun_add h₁ h₂, add_apply]

lemma lagPartialV_add (h₁ : DifferentiableAt ℝ L₁ q) (h₂ : DifferentiableAt ℝ L₂ q) :
    lagPartialV (fun p ↦ L₁ p + L₂ p) q = lagPartialV L₁ q + lagPartialV L₂ q := by
  rw [lagPartialV_eq_fderiv (h₁.fun_add h₂), lagPartialV_eq_fderiv h₁,
    lagPartialV_eq_fderiv h₂, fderiv_fun_add h₁ h₂, add_apply]

lemma lagPartialVm_add (h₁ : DifferentiableAt ℝ L₁ q) (h₂ : DifferentiableAt ℝ L₂ q) :
    lagPartialVm (fun p ↦ L₁ p + L₂ p) q = lagPartialVm L₁ q + lagPartialVm L₂ q := by
  rw [lagPartialVm_eq_fderiv (h₁.fun_add h₂), lagPartialVm_eq_fderiv h₁,
    lagPartialVm_eq_fderiv h₂, fderiv_fun_add h₁ h₂, add_apply]

lemma lagPartialT_sub (h₁ : DifferentiableAt ℝ L₁ q) (h₂ : DifferentiableAt ℝ L₂ q) :
    lagPartialT (fun p ↦ L₁ p - L₂ p) q = lagPartialT L₁ q - lagPartialT L₂ q := by
  rw [lagPartialT_eq_fderiv (h₁.fun_sub h₂), lagPartialT_eq_fderiv h₁,
    lagPartialT_eq_fderiv h₂, fderiv_fun_sub h₁ h₂, sub_apply]

lemma lagPartialTm_sub (h₁ : DifferentiableAt ℝ L₁ q) (h₂ : DifferentiableAt ℝ L₂ q) :
    lagPartialTm (fun p ↦ L₁ p - L₂ p) q = lagPartialTm L₁ q - lagPartialTm L₂ q := by
  rw [lagPartialTm_eq_fderiv (h₁.fun_sub h₂), lagPartialTm_eq_fderiv h₁,
    lagPartialTm_eq_fderiv h₂, fderiv_fun_sub h₁ h₂, sub_apply]

lemma lagPartialU_sub (h₁ : DifferentiableAt ℝ L₁ q) (h₂ : DifferentiableAt ℝ L₂ q) :
    lagPartialU (fun p ↦ L₁ p - L₂ p) q = lagPartialU L₁ q - lagPartialU L₂ q := by
  rw [lagPartialU_eq_fderiv (h₁.fun_sub h₂), lagPartialU_eq_fderiv h₁,
    lagPartialU_eq_fderiv h₂, fderiv_fun_sub h₁ h₂, sub_apply]

lemma lagPartialUm_sub (h₁ : DifferentiableAt ℝ L₁ q) (h₂ : DifferentiableAt ℝ L₂ q) :
    lagPartialUm (fun p ↦ L₁ p - L₂ p) q = lagPartialUm L₁ q - lagPartialUm L₂ q := by
  rw [lagPartialUm_eq_fderiv (h₁.fun_sub h₂), lagPartialUm_eq_fderiv h₁,
    lagPartialUm_eq_fderiv h₂, fderiv_fun_sub h₁ h₂, sub_apply]

lemma lagPartialV_sub (h₁ : DifferentiableAt ℝ L₁ q) (h₂ : DifferentiableAt ℝ L₂ q) :
    lagPartialV (fun p ↦ L₁ p - L₂ p) q = lagPartialV L₁ q - lagPartialV L₂ q := by
  rw [lagPartialV_eq_fderiv (h₁.fun_sub h₂), lagPartialV_eq_fderiv h₁,
    lagPartialV_eq_fderiv h₂, fderiv_fun_sub h₁ h₂, sub_apply]

lemma lagPartialVm_sub (h₁ : DifferentiableAt ℝ L₁ q) (h₂ : DifferentiableAt ℝ L₂ q) :
    lagPartialVm (fun p ↦ L₁ p - L₂ p) q = lagPartialVm L₁ q - lagPartialVm L₂ q := by
  rw [lagPartialVm_eq_fderiv (h₁.fun_sub h₂), lagPartialVm_eq_fderiv h₁,
    lagPartialVm_eq_fderiv h₂, fderiv_fun_sub h₁ h₂, sub_apply]

theorem contDiff_lagPartialT {n : ℕ} (hL : ContDiff ℝ (n + 1 : ℕ) L) :
    ContDiff ℝ n (lagPartialT L) :=
  contDiff_partial_of_fderiv (fun hp ↦ lagPartialT_eq_fderiv hp) hL

theorem contDiff_lagPartialTm {n : ℕ} (hL : ContDiff ℝ (n + 1 : ℕ) L) :
    ContDiff ℝ n (lagPartialTm L) :=
  contDiff_partial_of_fderiv (fun hp ↦ lagPartialTm_eq_fderiv hp) hL

theorem contDiff_lagPartialU {n : ℕ} (hL : ContDiff ℝ (n + 1 : ℕ) L) :
    ContDiff ℝ n (lagPartialU L) :=
  contDiff_partial_of_fderiv (fun hp ↦ lagPartialU_eq_fderiv hp) hL

theorem contDiff_lagPartialUm {n : ℕ} (hL : ContDiff ℝ (n + 1 : ℕ) L) :
    ContDiff ℝ n (lagPartialUm L) :=
  contDiff_partial_of_fderiv (fun hp ↦ lagPartialUm_eq_fderiv hp) hL

theorem contDiff_lagPartialV {n : ℕ} (hL : ContDiff ℝ (n + 1 : ℕ) L) :
    ContDiff ℝ n (lagPartialV L) :=
  contDiff_partial_of_fderiv (fun hp ↦ lagPartialV_eq_fderiv hp) hL

theorem contDiff_lagPartialVm {n : ℕ} (hL : ContDiff ℝ (n + 1 : ℕ) L) :
    ContDiff ℝ n (lagPartialVm L) :=
  contDiff_partial_of_fderiv (fun hp ↦ lagPartialVm_eq_fderiv hp) hL

theorem contDiffAt_lagPartialT {n : ℕ} (hL : ContDiffAt ℝ (n + 1 : ℕ) L q) :
    ContDiffAt ℝ n (lagPartialT L) q :=
  contDiffAt_partial_of_fderiv (fun hp ↦ lagPartialT_eq_fderiv hp) hL

theorem contDiffAt_lagPartialTm {n : ℕ} (hL : ContDiffAt ℝ (n + 1 : ℕ) L q) :
    ContDiffAt ℝ n (lagPartialTm L) q :=
  contDiffAt_partial_of_fderiv (fun hp ↦ lagPartialTm_eq_fderiv hp) hL

theorem contDiffAt_lagPartialU {n : ℕ} (hL : ContDiffAt ℝ (n + 1 : ℕ) L q) :
    ContDiffAt ℝ n (lagPartialU L) q :=
  contDiffAt_partial_of_fderiv (fun hp ↦ lagPartialU_eq_fderiv hp) hL

theorem contDiffAt_lagPartialUm {n : ℕ} (hL : ContDiffAt ℝ (n + 1 : ℕ) L q) :
    ContDiffAt ℝ n (lagPartialUm L) q :=
  contDiffAt_partial_of_fderiv (fun hp ↦ lagPartialUm_eq_fderiv hp) hL

theorem contDiffAt_lagPartialV {n : ℕ} (hL : ContDiffAt ℝ (n + 1 : ℕ) L q) :
    ContDiffAt ℝ n (lagPartialV L) q :=
  contDiffAt_partial_of_fderiv (fun hp ↦ lagPartialV_eq_fderiv hp) hL

theorem contDiffAt_lagPartialVm {n : ℕ} (hL : ContDiffAt ℝ (n + 1 : ℕ) L q) :
    ContDiffAt ℝ n (lagPartialVm L) q :=
  contDiffAt_partial_of_fderiv (fun hp ↦ lagPartialVm_eq_fderiv hp) hL

end LagPartialsDiff

/-- Delay 1-jet `(t, t - τ, u(t), u(t - τ), u̇(t), u̇(t - τ))` along a curve `u : ℝ → ℝ`. -/
noncomputable def delayJet1 (u : ℝ → ℝ) (τ t : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (t, t - τ, u t, u (t - τ), deriv u t, deriv u (t - τ))

lemma delayJet1_def (u : ℝ → ℝ) (τ t : ℝ) :
    delayJet1 u τ t = (t, t - τ, u t, u (t - τ), deriv u t, deriv u (t - τ)) := rfl

/-- Current-point total derivative operator `D = ∂_t + v ∂_u + a ∂_v` acting on delay
Lagrangians (`(t, tm, u, um, v, vm)`). -/
noncomputable def delayTotalDerivCurr (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (a : ℝ) : ℝ :=
  lagPartialT L q + q.2.2.2.2.1 * lagPartialU L q + a * lagPartialV L q

/-- Delayed-point total derivative operator `D⁻ = ∂_{t⁻} + v⁻ ∂_{u⁻} + a⁻ ∂_{v⁻}` acting on
delay Lagrangians (`(t, tm, u, um, v, vm)`). -/
noncomputable def delayTotalDerivMinus (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (am : ℝ) : ℝ :=
  lagPartialTm L q + q.2.2.2.2.2 * lagPartialUm L q + am * lagPartialVm L q

/-- Split total derivative `(D + D⁻) L` along `(q, a, am)`. -/
noncomputable def delayTotalDeriv (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (a am : ℝ) : ℝ :=
  delayTotalDerivCurr L q a + delayTotalDerivMinus L q am

lemma delayTotalDerivCurr_def (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (a : ℝ) :
    delayTotalDerivCurr L q a =
      lagPartialT L q + q.2.2.2.2.1 * lagPartialU L q + a * lagPartialV L q := rfl

lemma delayTotalDerivMinus_def (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (am : ℝ) :
    delayTotalDerivMinus L q am =
      lagPartialTm L q + q.2.2.2.2.2 * lagPartialUm L q + am * lagPartialVm L q := rfl

lemma delayTotalDeriv_def (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (a am : ℝ) :
    delayTotalDeriv L q a am = delayTotalDerivCurr L q a + delayTotalDerivMinus L q am := rfl

/-- Chain rule along a delay 1-jet curve `s ↦ delayJet1 u τ s`: under constant delay `τ`, its
derivative at `t` equals the split total derivative `(D + D⁻) L`. -/
theorem hasDerivAt_comp_delayJet1 {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ} {τ t : ℝ}
    (hL : DifferentiableAt ℝ L (delayJet1 u τ t))
    (hu : DifferentiableAt ℝ u t) (hum : DifferentiableAt ℝ u (t - τ))
    (hv : DifferentiableAt ℝ (deriv u) t) (hvm : DifferentiableAt ℝ (deriv u) (t - τ)) :
    HasDerivAt (fun s ↦ L (delayJet1 u τ s))
      (delayTotalDeriv L (delayJet1 u τ t) (deriv (deriv u) t) (deriv (deriv u) (t - τ))) t := by
  have htm : HasDerivAt (fun s ↦ s - τ) 1 t := (hasDerivAt_id t).sub_const τ
  have humc : HasDerivAt (fun s ↦ u (s - τ)) (deriv u (t - τ)) t := by
    simpa [Function.comp_def] using hum.hasDerivAt.comp_of_eq t htm rfl
  have hvmc : HasDerivAt (fun s ↦ deriv u (s - τ)) (deriv (deriv u) (t - τ)) t := by
    simpa [Function.comp_def] using hvm.hasDerivAt.comp_of_eq t htm rfl
  have hjet : HasDerivAt (fun s ↦ delayJet1 u τ s)
      (1, 1, deriv u t, deriv u (t - τ), deriv (deriv u) t, deriv (deriv u) (t - τ)) t :=
    (hasDerivAt_id t).prodMk (htm.prodMk (hu.hasDerivAt.prodMk
      (humc.prodMk (hv.hasDerivAt.prodMk hvmc))))
  refine (hL.hasFDerivAt.comp_hasDerivAt t hjet).congr_deriv ?_
  rw [fderiv_delayLag_eq hL]
  simp only [delayTotalDeriv_def, delayTotalDerivCurr_def, delayTotalDerivMinus_def, delayJet1_def]
  ring

/-- **Hermite cubic jet-realizability theorem**: for `τ ≠ 0` and any `t₀, u₀, um, v₀, vm : ℝ`,
there exists a smooth (`C^∞`) curve `u : ℝ → ℝ` whose delay 1-jet at `t₀` realizes `(t₀, t₀ - τ,
u₀, um, v₀, vm)`. -/
theorem exists_contDiff_delayJet1 {τ : ℝ} (hτ : τ ≠ 0) (t₀ u₀ um v₀ vm : ℝ) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ⊤ u ∧
      delayJet1 u τ t₀ = (t₀, t₀ - τ, u₀, um, v₀, vm) := by
  let a₂ : ℝ := (3 * (um - u₀) / τ ^ 2 + (2 * v₀ + vm) / τ)
  let a₃ : ℝ := (2 * (um - u₀) / τ ^ 3 + (v₀ + vm) / τ ^ 2)
  let u : ℝ → ℝ := fun t ↦
    u₀ + v₀ * (t - t₀) + a₂ * (t - t₀) ^ 2 + a₃ * (t - t₀) ^ 3
  have hu_cd : ContDiff ℝ ⊤ u := by
    have hs : ContDiff ℝ ⊤ (fun t : ℝ ↦ t - t₀) := contDiff_id.sub contDiff_const
    exact ((contDiff_const.add (contDiff_const.mul hs)).add
      (contDiff_const.mul (hs.pow 2))).add (contDiff_const.mul (hs.pow 3))
  have hderiv : ∀ t : ℝ, HasDerivAt u
      (v₀ + 2 * a₂ * (t - t₀) + 3 * a₃ * (t - t₀) ^ 2) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    have h2 : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 2) (2 * (t - t₀)) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ (s - t₀) * (s - t₀)) (2 * (t - t₀)) t := by
        refine (h1.mul h1).congr_deriv ?_
        ring
      exact hsq.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by ring)
    have h3 : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 3) (3 * (t - t₀) ^ 2) t := by
      have hcu : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 2 * (s - t₀)) (3 * (t - t₀) ^ 2) t := by
        refine (h2.mul h1).congr_deriv ?_
        ring
      exact hcu.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by ring)
    have h01 : HasDerivAt (fun s : ℝ ↦ u₀ + v₀ * (s - t₀)) (0 + v₀ * 1) t :=
      (hasDerivAt_const t u₀).add (h1.const_mul v₀)
    have ha := (h01.add (h2.const_mul a₂)).add (h3.const_mul a₃)
    refine ha.congr_deriv ?_
    ring
  have hut0 : u t₀ = u₀ := by simp [u]
  have hutm : u (t₀ - τ) = um := by
    simp only [u, a₂, a₃, sub_sub_cancel_left]
    field_simp [hτ]
    ring
  have hv0 : deriv u t₀ = v₀ := by
    rw [(hderiv t₀).deriv]
    simp
  have hvm : deriv u (t₀ - τ) = vm := by
    rw [(hderiv (t₀ - τ)).deriv]
    simp only [a₂, a₃, sub_sub_cancel_left]
    field_simp [hτ]
    ring
  exact ⟨u, hu_cd, by simp [delayJet1_def, hut0, hutm, hv0, hvm]⟩

/-- Symmetric 3-point 1-jet `(t⁺, t, t⁻, u⁺, u, u⁻, u̇⁺, u̇, u̇⁻)` for differential first
integrals `I`. -/
noncomputable def triJet1 (u : ℝ → ℝ) (τ t : ℝ) :
    ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (t + τ, t, t - τ, u (t + τ), u t, u (t - τ), deriv u (t + τ), deriv u t, deriv u (t - τ))

lemma triJet1_def (u : ℝ → ℝ) (τ t : ℝ) :
    triJet1 u τ t =
      (t + τ, t, t - τ, u (t + τ), u t, u (t - τ),
       deriv u (t + τ), deriv u t, deriv u (t - τ)) := rfl

/-- Total derivative `D⁻` at `(t⁻, u⁻, u̇⁻)` on 3-point functions `I(t⁺, t, t⁻, u⁺, u, u⁻, u̇⁺,
u̇, u̇⁻)`. -/
noncomputable def triTotalDerivMinus (I : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (am : ℝ) : ℝ :=
  let (tp, t, tm, u_p, u, um, vp, v, vm) := q
  deriv (fun s ↦ I (tp, t, s, u_p, u, um, vp, v, vm)) tm +
    vm * deriv (fun s ↦ I (tp, t, tm, u_p, u, s, vp, v, vm)) um +
    am * deriv (fun s ↦ I (tp, t, tm, u_p, u, um, vp, v, s)) vm

/-- Total derivative `D` at `(t, u, u̇)` on 3-point functions. -/
noncomputable def triTotalDerivCurr (I : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (a : ℝ) : ℝ :=
  let (tp, t, tm, u_p, u, um, vp, v, vm) := q
  deriv (fun s ↦ I (tp, s, tm, u_p, u, um, vp, v, vm)) t +
    v * deriv (fun s ↦ I (tp, t, tm, u_p, s, um, vp, v, vm)) u +
    a * deriv (fun s ↦ I (tp, t, tm, u_p, u, um, vp, s, vm)) v

/-- Total derivative `D⁺` at `(t⁺, u⁺, u̇⁺)` on 3-point functions. -/
noncomputable def triTotalDerivPlus (I : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ap : ℝ) : ℝ :=
  let (tp, t, tm, u_p, u, um, vp, v, vm) := q
  deriv (fun s ↦ I (s, t, tm, u_p, u, um, vp, v, vm)) tp +
    vp * deriv (fun s ↦ I (tp, t, tm, s, u, um, vp, v, vm)) u_p +
    ap * deriv (fun s ↦ I (tp, t, tm, u_p, u, um, s, v, vm)) vp

/-- Split 3-point total derivative operator `D̄ = D⁻ + D + D⁺`. -/
noncomputable def triTotalDerivBar (I : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ap a am : ℝ) : ℝ :=
  triTotalDerivMinus I q am + triTotalDerivCurr I q a + triTotalDerivPlus I q ap

lemma triTotalDerivMinus_def (I : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (tp t tm u_p u um vp v vm am : ℝ) :
    triTotalDerivMinus I (tp, t, tm, u_p, u, um, vp, v, vm) am =
      deriv (fun s ↦ I (tp, t, s, u_p, u, um, vp, v, vm)) tm +
        vm * deriv (fun s ↦ I (tp, t, tm, u_p, u, s, vp, v, vm)) um +
        am * deriv (fun s ↦ I (tp, t, tm, u_p, u, um, vp, v, s)) vm := rfl

lemma triTotalDerivCurr_def (I : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (tp t tm u_p u um vp v vm a : ℝ) :
    triTotalDerivCurr I (tp, t, tm, u_p, u, um, vp, v, vm) a =
      deriv (fun s ↦ I (tp, s, tm, u_p, u, um, vp, v, vm)) t +
        v * deriv (fun s ↦ I (tp, t, tm, u_p, s, um, vp, v, vm)) u +
        a * deriv (fun s ↦ I (tp, t, tm, u_p, u, um, vp, s, vm)) v := rfl

lemma triTotalDerivPlus_def (I : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (tp t tm u_p u um vp v vm ap : ℝ) :
    triTotalDerivPlus I (tp, t, tm, u_p, u, um, vp, v, vm) ap =
      deriv (fun s ↦ I (s, t, tm, u_p, u, um, vp, v, vm)) tp +
        vp * deriv (fun s ↦ I (tp, t, tm, s, u, um, vp, v, vm)) u_p +
        ap * deriv (fun s ↦ I (tp, t, tm, u_p, u, um, s, v, vm)) vp := rfl

lemma triTotalDerivBar_def (I : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ap a am : ℝ) :
    triTotalDerivBar I q ap a am =
      triTotalDerivMinus I q am + triTotalDerivCurr I q a + triTotalDerivPlus I q ap := rfl

/-- Chain rule along `s ↦ I (triJet1 u τ s)` under constant delay `τ`, matching `D̄(I)`. -/
theorem hasDerivAt_comp_triJet1 {I : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ}
    {u : ℝ → ℝ} {τ t : ℝ} (hI : DifferentiableAt ℝ I (triJet1 u τ t))
    (hup : DifferentiableAt ℝ u (t + τ)) (hu : DifferentiableAt ℝ u t)
    (hum : DifferentiableAt ℝ u (t - τ))
    (hvp : DifferentiableAt ℝ (deriv u) (t + τ)) (hv : DifferentiableAt ℝ (deriv u) t)
    (hvm : DifferentiableAt ℝ (deriv u) (t - τ)) :
    HasDerivAt (fun s ↦ I (triJet1 u τ s))
      (triTotalDerivBar I (triJet1 u τ t)
        (deriv (deriv u) (t + τ)) (deriv (deriv u) t) (deriv (deriv u) (t - τ))) t := by
  have htp : HasDerivAt (fun s ↦ s + τ) 1 t := (hasDerivAt_id t).add_const τ
  have htm : HasDerivAt (fun s ↦ s - τ) 1 t := (hasDerivAt_id t).sub_const τ
  have hupc : HasDerivAt (fun s ↦ u (s + τ)) (deriv u (t + τ)) t := by
    simpa [Function.comp_def] using hup.hasDerivAt.comp_of_eq t htp rfl
  have humc : HasDerivAt (fun s ↦ u (s - τ)) (deriv u (t - τ)) t := by
    simpa [Function.comp_def] using hum.hasDerivAt.comp_of_eq t htm rfl
  have hvpc : HasDerivAt (fun s ↦ deriv u (s + τ)) (deriv (deriv u) (t + τ)) t := by
    simpa [Function.comp_def] using hvp.hasDerivAt.comp_of_eq t htp rfl
  have hvmc : HasDerivAt (fun s ↦ deriv u (s - τ)) (deriv (deriv u) (t - τ)) t := by
    simpa [Function.comp_def] using hvm.hasDerivAt.comp_of_eq t htm rfl
  have hjet : HasDerivAt (fun s ↦ triJet1 u τ s)
      (1, 1, 1, deriv u (t + τ), deriv u t, deriv u (t - τ),
        deriv (deriv u) (t + τ), deriv (deriv u) t, deriv (deriv u) (t - τ)) t :=
    htp.prodMk ((hasDerivAt_id t).prodMk (htm.prodMk (hupc.prodMk (hu.hasDerivAt.prodMk
      (humc.prodMk (hvpc.prodMk (hv.hasDerivAt.prodMk hvmc)))))))
  refine (hI.hasFDerivAt.comp_hasDerivAt t hjet).congr_deriv ?_
  have hd : ((1 : ℝ), (1 : ℝ), (1 : ℝ), deriv u (t + τ), deriv u t, deriv u (t - τ),
      deriv (deriv u) (t + τ), deriv (deriv u) t, deriv (deriv u) (t - τ)) =
      (1, 0, 0, 0, 0, 0, 0, 0, 0) + (0, 1, 0, 0, 0, 0, 0, 0, 0) +
      (0, 0, 1, 0, 0, 0, 0, 0, 0) +
      deriv u (t + τ) • ((0 : ℝ), 0, 0, 1, 0, 0, 0, 0, 0) +
      deriv u t • ((0 : ℝ), 0, 0, 0, 1, 0, 0, 0, 0) +
      deriv u (t - τ) • ((0 : ℝ), 0, 0, 0, 0, 1, 0, 0, 0) +
      deriv (deriv u) (t + τ) • ((0 : ℝ), 0, 0, 0, 0, 0, 1, 0, 0) +
      deriv (deriv u) t • ((0 : ℝ), 0, 0, 0, 0, 0, 0, 1, 0) +
      deriv (deriv u) (t - τ) • ((0 : ℝ), 0, 0, 0, 0, 0, 0, 0, 1) := by
    ext <;> simp
  have e_tp : deriv (fun s ↦ I (s, t, t - τ, u (t + τ), u t, u (t - τ),
      deriv u (t + τ), deriv u t, deriv u (t - τ))) (t + τ) =
      fderiv ℝ I (triJet1 u τ t) (1, 0, 0, 0, 0, 0, 0, 0, 0) :=
    deriv_slice_eq_fderiv hI ((hasDerivAt_id (t + τ)).prodMk (hasDerivAt_const _ _)) rfl
  have e_t : deriv (fun s ↦ I (t + τ, s, t - τ, u (t + τ), u t, u (t - τ),
      deriv u (t + τ), deriv u t, deriv u (t - τ))) t =
      fderiv ℝ I (triJet1 u τ t) (0, 1, 0, 0, 0, 0, 0, 0, 0) :=
    deriv_slice_eq_fderiv hI
      ((hasDerivAt_const t _).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t _))) rfl
  have e_tm : deriv (fun s ↦ I (t + τ, t, s, u (t + τ), u t, u (t - τ),
      deriv u (t + τ), deriv u t, deriv u (t - τ))) (t - τ) =
      fderiv ℝ I (triJet1 u τ t) (0, 0, 1, 0, 0, 0, 0, 0, 0) :=
    deriv_slice_eq_fderiv hI ((hasDerivAt_const (t - τ) _).prodMk
      ((hasDerivAt_const (t - τ) _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)))) rfl
  have e_up : deriv (fun s ↦ I (t + τ, t, t - τ, s, u t, u (t - τ),
      deriv u (t + τ), deriv u t, deriv u (t - τ))) (u (t + τ)) =
      fderiv ℝ I (triJet1 u τ t) (0, 0, 0, 1, 0, 0, 0, 0, 0) :=
    deriv_slice_eq_fderiv hI ((hasDerivAt_const (u (t + τ)) _).prodMk
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
        ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))))) rfl
  have e_u : deriv (fun s ↦ I (t + τ, t, t - τ, u (t + τ), s, u (t - τ),
      deriv u (t + τ), deriv u t, deriv u (t - τ))) (u t) =
      fderiv ℝ I (triJet1 u τ t) (0, 0, 0, 0, 1, 0, 0, 0, 0) :=
    deriv_slice_eq_fderiv hI ((hasDerivAt_const (u t) _).prodMk
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
        ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)))))) rfl
  have e_um : deriv (fun s ↦ I (t + τ, t, t - τ, u (t + τ), u t, s,
      deriv u (t + τ), deriv u t, deriv u (t - τ))) (u (t - τ)) =
      fderiv ℝ I (triJet1 u τ t) (0, 0, 0, 0, 0, 1, 0, 0, 0) :=
    deriv_slice_eq_fderiv hI ((hasDerivAt_const (u (t - τ)) _).prodMk
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
        ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
          ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))))))) rfl
  have e_vp : deriv (fun s ↦ I (t + τ, t, t - τ, u (t + τ), u t, u (t - τ),
      s, deriv u t, deriv u (t - τ))) (deriv u (t + τ)) =
      fderiv ℝ I (triJet1 u τ t) (0, 0, 0, 0, 0, 0, 1, 0, 0) :=
    deriv_slice_eq_fderiv hI ((hasDerivAt_const (deriv u (t + τ)) _).prodMk
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
        ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
          ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))))))))
      rfl
  have e_v : deriv (fun s ↦ I (t + τ, t, t - τ, u (t + τ), u t, u (t - τ),
      deriv u (t + τ), s, deriv u (t - τ))) (deriv u t) =
      fderiv ℝ I (triJet1 u τ t) (0, 0, 0, 0, 0, 0, 0, 1, 0) :=
    deriv_slice_eq_fderiv hI ((hasDerivAt_const (deriv u t) _).prodMk
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
        ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
          ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
            ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))))))))) rfl
  have e_vm : deriv (fun s ↦ I (t + τ, t, t - τ, u (t + τ), u t, u (t - τ),
      deriv u (t + τ), deriv u t, s)) (deriv u (t - τ)) =
      fderiv ℝ I (triJet1 u τ t) (0, 0, 0, 0, 0, 0, 0, 0, 1) :=
    deriv_slice_eq_fderiv hI ((hasDerivAt_const (deriv u (t - τ)) _).prodMk
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
        ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
          ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
            ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))))))))) rfl
  conv_lhs => rw [hd]
  rw [map_add, map_add, map_add, map_add, map_add, map_add, map_add, map_add,
    map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  simp only [triTotalDerivBar_def, triTotalDerivMinus_def, triTotalDerivCurr_def,
    triTotalDerivPlus_def, triJet1_def, e_tp, e_t, e_tm, e_up, e_u, e_um, e_vp, e_v, e_vm]
  ring

/-! ### 2. Shift operators and delay uniformity -/

/-- Forward shift operator `(S_+ f)(t) = f(t + τ)`. -/
def shiftPlus (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := f (t + τ)

/-- Backward shift operator `(S_- f)(t) = f(t - τ)`. -/
def shiftMinus (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := f (t - τ)

lemma shiftPlus_def (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) : shiftPlus τ f t = f (t + τ) := rfl
lemma shiftMinus_def (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) : shiftMinus τ f t = f (t - τ) := rfl

@[simp] lemma shiftPlus_shiftMinus (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    shiftPlus τ (shiftMinus τ f) t = f t := by
  simp [shiftPlus_def, shiftMinus_def]

@[simp] lemma shiftMinus_shiftPlus (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    shiftMinus τ (shiftPlus τ f) t = f t := by
  simp [shiftPlus_def, shiftMinus_def]

@[simp] lemma deriv_shiftPlus (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deriv (shiftPlus τ f) t = shiftPlus τ (deriv f) t := by
  have hfn : shiftPlus τ f = fun s ↦ f (s + τ) := rfl
  rw [hfn, shiftPlus_def]
  by_cases hf : DifferentiableAt ℝ f (t + τ)
  · exact ((hf.hasDerivAt.comp_of_eq t ((hasDerivAt_id t).add_const τ) rfl).congr_deriv
      (by simp)).deriv
  · have hfc : ¬ DifferentiableAt ℝ (fun s ↦ f (s + τ)) t := fun h ↦
      hf (by
        have hc : DifferentiableAt ℝ ((fun s ↦ f (s + τ)) ∘ fun x ↦ x - τ) (t + τ) :=
          DifferentiableAt.comp (t + τ) (by simpa using h) ((differentiableAt_id).sub_const τ)
        simpa [Function.comp_def, sub_add_cancel] using hc)
    rw [deriv_zero_of_not_differentiableAt hfc, deriv_zero_of_not_differentiableAt hf]

@[simp] lemma deriv_shiftMinus (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deriv (shiftMinus τ f) t = shiftMinus τ (deriv f) t := by
  have hfn : shiftMinus τ f = fun s ↦ f (s - τ) := rfl
  rw [hfn, shiftMinus_def]
  by_cases hf : DifferentiableAt ℝ f (t - τ)
  · exact ((hf.hasDerivAt.comp_of_eq t ((hasDerivAt_id t).sub_const τ) rfl).congr_deriv
      (by simp)).deriv
  · have hfc : ¬ DifferentiableAt ℝ (fun s ↦ f (s - τ)) t := fun h ↦
      hf (by
        have hc : DifferentiableAt ℝ ((fun s ↦ f (s - τ)) ∘ fun x ↦ x + τ) (t - τ) :=
          DifferentiableAt.comp (t - τ) (by simpa using h) ((differentiableAt_id).add_const τ)
        simpa [Function.comp_def, add_sub_cancel_right] using hc)
    rw [deriv_zero_of_not_differentiableAt hfc, deriv_zero_of_not_differentiableAt hf]

/-- Equivalence between `(S_+ - 1)(S_- - 1) g = 0` and `g(t + τ) - 2 g(t) + g(t - τ) = 0`. -/
theorem shiftPlus_shiftMinus_sub_eq (τ : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    (shiftPlus τ (fun s ↦ shiftMinus τ g s - g s) t - (shiftMinus τ g t - g t)) =
      -(g (t + τ) - 2 * g t + g (t - τ)) := by
  simp only [shiftPlus_def, shiftMinus_def, add_sub_cancel_right]
  ring

/-- Regular-delay interval invariance condition `ξ(t + τ, u⁺) - 2 ξ(t, u) + ξ(t - τ, u⁻) = 0`. -/
def IsDelayUniform (τ : ℝ) (X : PlanarVectorField) : Prop :=
  ∀ t u_plus u u_minus : ℝ, X.xi (t + τ) u_plus - 2 * X.xi t u + X.xi (t - τ) u_minus = 0

@[simp, grind =] lemma isDelayUniform_iff (τ : ℝ) (X : PlanarVectorField) :
    IsDelayUniform τ X ↔
      ∀ t u_plus u u_minus : ℝ, X.xi (t + τ) u_plus - 2 * X.xi t u + X.xi (t - τ) u_minus = 0 :=
  Iff.rfl

/-- `IsDelayUniform` implies `ξ(t, u₁) = ξ(t, u₂)` for all `t, u₁, u₂`, i.e., `ξ` is
state-independent (`ξ = ξ(t)`). -/
theorem IsDelayUniform.xi_eq {τ : ℝ} {X : PlanarVectorField} (hX : IsDelayUniform τ X)
    (t u₁ u₂ : ℝ) : X.xi t u₁ = X.xi t u₂ := by
  have h1 := hX t 0 u₁ 0
  have h2 := hX t 0 u₂ 0
  linarith

/-- Equivalence between pointwise `IsDelayUniform τ X` and curve-level regularity `∀ u, C^∞ u →
∀ t, ξ^+ - 2 ξ + ξ^- = 0` for any `τ ≠ 0`. -/
theorem isDelayUniform_iff_curve_regular {τ : ℝ} (hτ : τ ≠ 0) (X : PlanarVectorField) :
    IsDelayUniform τ X ↔
      ∀ u : ℝ → ℝ, ContDiff ℝ ⊤ u →
        ∀ t : ℝ, X.xi (t + τ) (u (t + τ)) - 2 * X.xi t (u t) + X.xi (t - τ) (u (t - τ)) = 0 := by
  refine ⟨fun hX u _ t ↦ hX t (u (t + τ)) (u t) (u (t - τ)), fun hc t u_plus u u_minus ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦
    u + ((u_plus - u_minus) / (2 * τ)) * (s - t) +
      ((u_plus - 2 * u + u_minus) / (2 * τ ^ 2)) * (s - t) ^ 2
  have hg : ContDiff ℝ ⊤ g :=
    (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).add
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))
  have hgp : g (t + τ) = u_plus := by
    simp only [g, add_sub_cancel_left]
    field_simp [hτ]
    ring
  have hg0 : g t = u := by simp [g]
  have hgm : g (t - τ) = u_minus := by
    simp only [g, sub_sub_cancel_left]
    field_simp [hτ]
    ring
  simpa [hgp, hg0, hgm] using hc g hg t

/-! ### 3. Prolonged delay generators and DODE symmetry -/

namespace PlanarVectorField

/-- Prolonged point vector field action `X̃(L)` on a delay Lagrangian `L(t, tm, u, um, v, vm)`. -/
noncomputable def prolongDelayLag (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let (t, tm, u, um, v, vm) := q
  X.xi t u * lagPartialT L q + X.xi tm um * lagPartialTm L q +
    X.eta t u * lagPartialU L q + X.eta tm um * lagPartialUm L q +
    X.prolong1 t u v * lagPartialV L q + X.prolong1 tm um vm * lagPartialVm L q

/-- Infinitesimal Lagrangian invariance expression `X̃(L) + L · D(ξ)`. -/
noncomputable def delayLagInvarianceExpr (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let (t, _, u, _, v, _) := q
  X.prolongDelayLag L q + L q * planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t u v

lemma prolongDelayLag_def (X : PlanarVectorField) (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (t tm u um v vm : ℝ) :
    X.prolongDelayLag L (t, tm, u, um, v, vm) =
      X.xi t u * lagPartialT L (t, tm, u, um, v, vm) +
      X.xi tm um * lagPartialTm L (t, tm, u, um, v, vm) +
      X.eta t u * lagPartialU L (t, tm, u, um, v, vm) +
      X.eta tm um * lagPartialUm L (t, tm, u, um, v, vm) +
      X.prolong1 t u v * lagPartialV L (t, tm, u, um, v, vm) +
      X.prolong1 tm um vm * lagPartialVm L (t, tm, u, um, v, vm) := rfl

lemma delayLagInvarianceExpr_def (X : PlanarVectorField) (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (t tm u um v vm : ℝ) :
    X.delayLagInvarianceExpr L (t, tm, u, um, v, vm) =
      X.prolongDelayLag L (t, tm, u, um, v, vm) +
        L (t, tm, u, um, v, vm) * planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t u v := rfl

/-- Strict invariance of a delay Lagrangian `L` under point vector field `X`. -/
def IsDelayLagInvariant (X : PlanarVectorField) (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∀ q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ, X.delayLagInvarianceExpr L q = 0

@[simp, grind =] lemma isDelayLagInvariant_iff (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) :
    IsDelayLagInvariant X L ↔ ∀ q, X.delayLagInvarianceExpr L q = 0 := Iff.rfl

/-- Prolonged generator action `X̃(F)(amm, am, vm, v, vmm, um, u, umm, t, tm, tmm)` on the
11-variable right-hand side of a second-order two-delay DODE. -/
noncomputable def prolongTwoDelayRhs (X : PlanarVectorField)
    (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let (amm, am, vm, v, vmm, um, u, umm, t, tm, tmm) := z
  fderiv ℝ F z
    (X.prolong2 tmm umm vmm amm, X.prolong2 tm um vm am,
     X.prolong1 tm um vm, X.prolong1 t u v, X.prolong1 tmm umm vmm,
     X.eta tm um, X.eta t u, X.eta tmm umm,
     X.xi t u, X.xi tm um, X.xi tmm umm)

/-- Prolonged generator action `X̃(a - F(z))` on the two-delay DODE residual. -/
noncomputable def prolongTwoDelayResidual (X : PlanarVectorField)
    (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (a : ℝ) : ℝ :=
  let (_, _, _, v, _, _, u, _, t, _, _) := z
  X.prolong2 t u v a - X.prolongTwoDelayRhs F z

lemma prolongTwoDelayRhs_def (X : PlanarVectorField)
    (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (amm am vm v vmm um u umm t tm tmm : ℝ) :
    X.prolongTwoDelayRhs F (amm, am, vm, v, vmm, um, u, umm, t, tm, tmm) =
      fderiv ℝ F (amm, am, vm, v, vmm, um, u, umm, t, tm, tmm)
        (X.prolong2 tmm umm vmm amm, X.prolong2 tm um vm am,
         X.prolong1 tm um vm, X.prolong1 t u v, X.prolong1 tmm umm vmm,
         X.eta tm um, X.eta t u, X.eta tmm umm,
         X.xi t u, X.xi tm um, X.xi tmm umm) := rfl

lemma prolongTwoDelayResidual_def (X : PlanarVectorField)
    (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (amm am vm v vmm um u umm t tm tmm a : ℝ) :
    X.prolongTwoDelayResidual F (amm, am, vm, v, vmm, um, u, umm, t, tm, tmm) a =
      X.prolong2 t u v a -
        X.prolongTwoDelayRhs F (amm, am, vm, v, vmm, um, u, umm, t, tm, tmm) := rfl

/-- Lie point symmetry criterion for a second-order two-delay DODE `u'' = F(...)` with constant
delay `τ`. -/
def IsTwoDelayDodeSymmetry (τ : ℝ) (X : PlanarVectorField)
    (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) : Prop :=
  IsDelayUniform τ X ∧
    ∀ (amm am vm v vmm um u umm t : ℝ),
      let z := (amm, am, vm, v, vmm, um, u, umm, t, t - τ, t - 2 * τ)
      X.prolong2 t u v (F z) = X.prolongTwoDelayRhs F z

lemma isTwoDelayDodeSymmetry_def (τ : ℝ) (X : PlanarVectorField)
    (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) :
    IsTwoDelayDodeSymmetry τ X F ↔
      IsDelayUniform τ X ∧
        ∀ (amm am vm v vmm um u umm t : ℝ),
          let z := (amm, am, vm, v, vmm, um, u, umm, t, t - τ, t - 2 * τ)
          X.prolong2 t u v (F z) = X.prolongTwoDelayRhs F z := Iff.rfl

/-- Equivalence between `IsTwoDelayDodeSymmetry` and vanishing of `prolongTwoDelayResidual` on
the equation manifold `a = F(z)`. -/
theorem isTwoDelayDodeSymmetry_iff_residual (τ : ℝ) (X : PlanarVectorField)
    (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) :
    IsTwoDelayDodeSymmetry τ X F ↔
      IsDelayUniform τ X ∧
        ∀ (amm am vm v vmm um u umm t : ℝ),
          let z := (amm, am, vm, v, vmm, um, u, umm, t, t - τ, t - 2 * τ)
          X.prolongTwoDelayResidual F z (F z) = 0 := by
  simp [isTwoDelayDodeSymmetry_def, prolongTwoDelayResidual_def, sub_eq_zero]

end PlanarVectorField

/-! ### 4. Variational and Noether curve/jet operators (shared API for Wave 2) -/

/-- Sum of shifted canonical momenta `∂L/∂u̇ + (∂L/∂u̇⁻)^+` along `u : ℝ → ℝ`. -/
noncomputable def delayMomentumSum (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ)
    (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  lagPartialV L (delayJet1 u τ t) + lagPartialVm L (delayJet1 u τ (t + τ))

/-- Jet-coordinate version of `delayMomentumSum` at `(q, qp)` where `qp` is the shifted 1-jet. -/
noncomputable def delayMomentumSumJet (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q qp : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  lagPartialV L q + lagPartialVm L qp

lemma delayMomentumSum_def (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    delayMomentumSum L τ u t =
      lagPartialV L (delayJet1 u τ t) + lagPartialVm L (delayJet1 u τ (t + τ)) := rfl

lemma delayMomentumSumJet_def (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q qp : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :
    delayMomentumSumJet L q qp = lagPartialV L q + lagPartialVm L qp := rfl

lemma delayMomentumSum_eq_jet (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    delayMomentumSum L τ u t =
      delayMomentumSumJet L (delayJet1 u τ t) (delayJet1 u τ (t + τ)) := rfl

/-- Elsgolts extremal expression `∂L/∂u + (∂L/∂u⁻)^+ - D(∂L/∂u̇ + (∂L/∂u̇⁻)^+)` along a curve `u
: ℝ → ℝ`. -/
noncomputable def elsgoltsCurve (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ)
    (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  lagPartialU L (delayJet1 u τ t) + lagPartialUm L (delayJet1 u τ (t + τ)) -
    deriv (delayMomentumSum L τ u) t

/-- Jet-coordinate Elsgolts operator evaluated at `(q, qp)` and accelerations `(ap, a, am)`. -/
noncomputable def elsgoltsJet (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q qp : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ap a am : ℝ) : ℝ :=
  lagPartialU L q + lagPartialUm L qp -
    delayTotalDeriv (lagPartialV L) q a am - delayTotalDeriv (lagPartialVm L) qp ap a

lemma elsgoltsCurve_def (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    elsgoltsCurve L τ u t =
      lagPartialU L (delayJet1 u τ t) + lagPartialUm L (delayJet1 u τ (t + τ)) -
        deriv (delayMomentumSum L τ u) t := rfl

lemma elsgoltsJet_def (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q qp : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ap a am : ℝ) :
    elsgoltsJet L q qp ap a am =
      lagPartialU L q + lagPartialUm L qp -
        delayTotalDeriv (lagPartialV L) q a am - delayTotalDeriv (lagPartialVm L) qp ap a := rfl

/-- Horizontal variational expression `∂L/∂t + (∂L/∂t⁻)^+ + D(u̇ (∂L/∂u̇ + (∂L/∂u̇⁻)^+)) - D(L)`
along `u : ℝ → ℝ`. -/
noncomputable def horizCurve (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ)
    (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  lagPartialT L (delayJet1 u τ t) + lagPartialTm L (delayJet1 u τ (t + τ)) +
    deriv (fun s ↦ deriv u s * delayMomentumSum L τ u s) t -
    deriv (fun s ↦ L (delayJet1 u τ s)) t

/-- Jet-coordinate horizontal variational operator at `(q, qp)` and accelerations `(ap, a, am)`.
-/
noncomputable def horizJet (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q qp : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ap a am : ℝ) : ℝ :=
  lagPartialT L q + lagPartialTm L qp +
    a * delayMomentumSumJet L q qp +
    q.2.2.2.2.1 * (delayTotalDeriv (lagPartialV L) q a am +
      delayTotalDeriv (lagPartialVm L) qp ap a) -
    delayTotalDeriv L q a am

lemma horizCurve_def (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    horizCurve L τ u t =
      lagPartialT L (delayJet1 u τ t) + lagPartialTm L (delayJet1 u τ (t + τ)) +
        deriv (fun s ↦ deriv u s * delayMomentumSum L τ u s) t -
        deriv (fun s ↦ L (delayJet1 u τ s)) t := rfl

lemma horizJet_def (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q qp : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ap a am : ℝ) :
    horizJet L q qp ap a am =
      lagPartialT L q + lagPartialTm L qp +
        a * delayMomentumSumJet L q qp +
        q.2.2.2.2.1 * (delayTotalDeriv (lagPartialV L) q a am +
          delayTotalDeriv (lagPartialVm L) qp ap a) -
        delayTotalDeriv L q a am := rfl

/-- Local extremal equation expression `ξ · δL/δt + η · δL/δu_(E)` along `u : ℝ → ℝ`. -/
noncomputable def localExtremalCurve (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  X.xi t (u t) * horizCurve L τ u t + X.eta t (u t) * elsgoltsCurve L τ u t

/-- Jet-coordinate local extremal expression. -/
noncomputable def localExtremalJet (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q qp : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ap a am : ℝ) : ℝ :=
  X.xi q.1 q.2.2.1 * horizJet L q qp ap a am +
    X.eta q.1 q.2.2.1 * elsgoltsJet L q qp ap a am

lemma localExtremalCurve_def (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    localExtremalCurve X L τ u t =
      X.xi t (u t) * horizCurve L τ u t + X.eta t (u t) * elsgoltsCurve L τ u t := rfl

lemma localExtremalJet_def (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q qp : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ap a am : ℝ) :
    localExtremalJet X L q qp ap a am =
      X.xi q.1 q.2.2.1 * horizJet L q qp ap a am +
        X.eta q.1 q.2.2.1 * elsgoltsJet L q qp ap a am := rfl

/-- Delay Noether conserved current `ξ L + (η - u̇ ξ)(∂L/∂u̇ + (∂L/∂u̇⁻)^+)` along `u : ℝ → ℝ`. -/
noncomputable def delayNoetherCharge (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  X.xi t (u t) * L (delayJet1 u τ t) +
    (X.eta t (u t) - deriv u t * X.xi t (u t)) * delayMomentumSum L τ u t

/-- Jet-coordinate delay Noether conserved current. -/
noncomputable def delayNoetherChargeJet (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (q qp : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  X.xi q.1 q.2.2.1 * L q +
    (X.eta q.1 q.2.2.1 - q.2.2.2.2.1 * X.xi q.1 q.2.2.1) * delayMomentumSumJet L q qp

lemma delayNoetherCharge_def (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    delayNoetherCharge X L τ u t =
      X.xi t (u t) * L (delayJet1 u τ t) +
        (X.eta t (u t) - deriv u t * X.xi t (u t)) * delayMomentumSum L τ u t := rfl

lemma delayNoetherChargeJet_def (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (q qp : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :
    delayNoetherChargeJet X L q qp =
      X.xi q.1 q.2.2.1 * L q +
        (X.eta q.1 q.2.2.1 - q.2.2.2.2.1 * X.xi q.1 q.2.2.1) * delayMomentumSumJet L q qp := rfl

lemma delayNoetherCharge_eq_jet (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    delayNoetherCharge X L τ u t =
      delayNoetherChargeJet X L (delayJet1 u τ t) (delayJet1 u τ (t + τ)) := rfl

/-- Boundary/difference flux expression `ξ⁻ ∂L/∂t⁻ + η⁻ ∂L/∂u⁻ + (D⁻(η⁻) - u̇⁻ D⁻(ξ⁻)) ∂L/∂u̇⁻`
along `u : ℝ → ℝ`. -/
noncomputable def delayDiffTerm (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  X.xi (t - τ) (u (t - τ)) * lagPartialTm L (delayJet1 u τ t) +
    X.eta (t - τ) (u (t - τ)) * lagPartialUm L (delayJet1 u τ t) +
    X.prolong1 (t - τ) (u (t - τ)) (deriv u (t - τ)) * lagPartialVm L (delayJet1 u τ t)

/-- Jet-coordinate boundary/difference flux expression. -/
noncomputable def delayDiffTermJet (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  X.xi q.2.1 q.2.2.2.1 * lagPartialTm L q +
    X.eta q.2.1 q.2.2.2.1 * lagPartialUm L q +
    X.prolong1 q.2.1 q.2.2.2.1 q.2.2.2.2.2 * lagPartialVm L q

lemma delayDiffTerm_def (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    delayDiffTerm X L τ u t =
      X.xi (t - τ) (u (t - τ)) * lagPartialTm L (delayJet1 u τ t) +
        X.eta (t - τ) (u (t - τ)) * lagPartialUm L (delayJet1 u τ t) +
        X.prolong1 (t - τ) (u (t - τ)) (deriv u (t - τ)) *
          lagPartialVm L (delayJet1 u τ t) := rfl

lemma delayDiffTermJet_def (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :
    delayDiffTermJet X L q =
      X.xi q.2.1 q.2.2.2.1 * lagPartialTm L q +
        X.eta q.2.1 q.2.2.2.1 * lagPartialUm L q +
        X.prolong1 q.2.1 q.2.2.2.1 q.2.2.2.2.2 * lagPartialVm L q := rfl

lemma delayDiffTerm_eq_jet (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    delayDiffTerm X L τ u t = delayDiffTermJet X L (delayJet1 u τ t) := rfl

/-- Shift identity showing that `delayDiffTerm X L τ u (t + τ)` equals the shifted boundary-flux
expression involving `L⁺` at `delayJet1 u τ (t + τ)`. -/
theorem delayDiffTerm_shift_eq (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    delayDiffTerm X L τ u (t + τ) =
      X.xi t (u t) * lagPartialTm L (delayJet1 u τ (t + τ)) +
        X.eta t (u t) * lagPartialUm L (delayJet1 u τ (t + τ)) +
        X.prolong1 t (u t) (deriv u t) * lagPartialVm L (delayJet1 u τ (t + τ)) := by
  simp [delayDiffTerm_def]

/-- Derivative of the shifted delay 1-jet curve `s ↦ delayJet1 u τ (s + τ)`. -/
theorem hasDerivAt_delayJet1_shift {u : ℝ → ℝ} {τ t : ℝ}
    (hup : DifferentiableAt ℝ u (t + τ)) (hu : DifferentiableAt ℝ u t)
    (hvp : DifferentiableAt ℝ (deriv u) (t + τ)) (hv : DifferentiableAt ℝ (deriv u) t) :
    HasDerivAt (fun s ↦ delayJet1 u τ (s + τ))
      (1, 1, deriv u (t + τ), deriv u t, deriv (deriv u) (t + τ), deriv (deriv u) t) t := by
  have htp : HasDerivAt (fun s ↦ s + τ) 1 t := (hasDerivAt_id t).add_const τ
  have hupc : HasDerivAt (fun s ↦ u (s + τ)) (deriv u (t + τ)) t := by
    simpa [Function.comp_def] using hup.hasDerivAt.comp_of_eq t htp rfl
  have hvpc : HasDerivAt (fun s ↦ deriv u (s + τ)) (deriv (deriv u) (t + τ)) t := by
    simpa [Function.comp_def] using hvp.hasDerivAt.comp_of_eq t htp rfl
  have htm : HasDerivAt (fun s ↦ s + τ - τ) 1 t :=
    (hasDerivAt_id t).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ add_sub_cancel_right s τ)
  have huc : HasDerivAt (fun s ↦ u (s + τ - τ)) (deriv u t) t := by
    simpa [add_sub_cancel_right] using hu.hasDerivAt
  have hvc : HasDerivAt (fun s ↦ deriv u (s + τ - τ)) (deriv (deriv u) t) t := by
    simpa [add_sub_cancel_right] using hv.hasDerivAt
  exact htp.prodMk (htm.prodMk (hupc.prodMk (huc.prodMk (hvpc.prodMk hvc))))

/-- Derivative of `delayMomentumSum L τ u` at `t` for `C²` `L` and twice differentiable `u`. -/
theorem hasDerivAt_delayMomentumSum {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ}
    {τ t : ℝ} (hL : ContDiffAt ℝ 2 L (delayJet1 u τ t))
    (hLp : ContDiffAt ℝ 2 L (delayJet1 u τ (t + τ)))
    (hup : DifferentiableAt ℝ u (t + τ)) (hu : DifferentiableAt ℝ u t)
    (hum : DifferentiableAt ℝ u (t - τ))
    (hvp : DifferentiableAt ℝ (deriv u) (t + τ)) (hv : DifferentiableAt ℝ (deriv u) t)
    (hvm : DifferentiableAt ℝ (deriv u) (t - τ)) :
    HasDerivAt (delayMomentumSum L τ u)
      (delayTotalDeriv (lagPartialV L) (delayJet1 u τ t)
          (deriv (deriv u) t) (deriv (deriv u) (t - τ)) +
        delayTotalDeriv (lagPartialVm L) (delayJet1 u τ (t + τ))
          (deriv (deriv u) (t + τ)) (deriv (deriv u) t)) t := by
  have hLVd : DifferentiableAt ℝ (lagPartialV L) (delayJet1 u τ t) :=
    (contDiffAt_lagPartialV (n := 1) hL).differentiableAt (by norm_num)
  have hLVmd : DifferentiableAt ℝ (lagPartialVm L) (delayJet1 u τ (t + τ)) :=
    (contDiffAt_lagPartialVm (n := 1) hLp).differentiableAt (by norm_num)
  have h1 : HasDerivAt (fun s ↦ lagPartialV L (delayJet1 u τ s))
      (delayTotalDeriv (lagPartialV L) (delayJet1 u τ t)
        (deriv (deriv u) t) (deriv (deriv u) (t - τ))) t :=
    hasDerivAt_comp_delayJet1 hLVd hu hum hv hvm
  have h2 : HasDerivAt (fun s ↦ lagPartialVm L (delayJet1 u τ (s + τ)))
      (delayTotalDeriv (lagPartialVm L) (delayJet1 u τ (t + τ))
        (deriv (deriv u) (t + τ)) (deriv (deriv u) t)) t := by
    have hcomp := hLVmd.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_delayJet1_shift hup hu hvp hv)
    refine hcomp.congr_deriv ?_
    rw [fderiv_delayLag_eq hLVmd]
    simp only [delayTotalDeriv_def, delayTotalDerivCurr_def, delayTotalDerivMinus_def,
      delayJet1_def, add_sub_cancel_right]
    ring
  exact h1.add h2

/-- Equality between curve-level `elsgoltsCurve` and jet-level `elsgoltsJet` for `C²` `L` and
twice differentiable `u`. -/
theorem elsgoltsCurve_eq_elsgoltsJet {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ} {τ t : ℝ}
    (hL : ContDiffAt ℝ 2 L (delayJet1 u τ t))
    (hLp : ContDiffAt ℝ 2 L (delayJet1 u τ (t + τ)))
    (hup : DifferentiableAt ℝ u (t + τ)) (hu : DifferentiableAt ℝ u t)
    (hum : DifferentiableAt ℝ u (t - τ))
    (hvp : DifferentiableAt ℝ (deriv u) (t + τ)) (hv : DifferentiableAt ℝ (deriv u) t)
    (hvm : DifferentiableAt ℝ (deriv u) (t - τ)) :
    elsgoltsCurve L τ u t =
      elsgoltsJet L (delayJet1 u τ t) (delayJet1 u τ (t + τ))
        (deriv (deriv u) (t + τ)) (deriv (deriv u) t) (deriv (deriv u) (t - τ)) := by
  have hm := hasDerivAt_delayMomentumSum hL hLp hup hu hum hvp hv hvm
  simp only [elsgoltsCurve_def, elsgoltsJet_def, hm.deriv]
  ring

/-- Equality between curve-level `horizCurve` and jet-level `horizJet` for `C²` `L` and twice
differentiable `u`. -/
theorem horizCurve_eq_horizJet {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ} {τ t : ℝ}
    (hL : ContDiffAt ℝ 2 L (delayJet1 u τ t))
    (hLp : ContDiffAt ℝ 2 L (delayJet1 u τ (t + τ)))
    (hup : DifferentiableAt ℝ u (t + τ)) (hu : DifferentiableAt ℝ u t)
    (hum : DifferentiableAt ℝ u (t - τ))
    (hvp : DifferentiableAt ℝ (deriv u) (t + τ)) (hv : DifferentiableAt ℝ (deriv u) t)
    (hvm : DifferentiableAt ℝ (deriv u) (t - τ)) :
    horizCurve L τ u t =
      horizJet L (delayJet1 u τ t) (delayJet1 u τ (t + τ))
        (deriv (deriv u) (t + τ)) (deriv (deriv u) t) (deriv (deriv u) (t - τ)) := by
  have hm := hasDerivAt_delayMomentumSum hL hLp hup hu hum hvp hv hvm
  have hprod : HasDerivAt (fun s ↦ deriv u s * delayMomentumSum L τ u s)
      (deriv (deriv u) t * delayMomentumSum L τ u t +
        deriv u t * (delayTotalDeriv (lagPartialV L) (delayJet1 u τ t)
          (deriv (deriv u) t) (deriv (deriv u) (t - τ)) +
          delayTotalDeriv (lagPartialVm L) (delayJet1 u τ (t + τ))
            (deriv (deriv u) (t + τ)) (deriv (deriv u) t))) t :=
    (hv.hasDerivAt).mul hm
  have hLc := hasDerivAt_comp_delayJet1 (hL.differentiableAt (by norm_num)) hu hum hv hvm
  rw [horizCurve_def, hprod.deriv, hLc.deriv]
  simp only [horizJet_def, delayMomentumSum_eq_jet, delayMomentumSumJet_def, delayJet1_def]
  ring

/-- Equality between curve-level `localExtremalCurve` and jet-level `localExtremalJet` for `C²`
`L` and twice differentiable `u`. -/
theorem localExtremalCurve_eq_localExtremalJet (X : PlanarVectorField)
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ} {τ t : ℝ}
    (hL : ContDiffAt ℝ 2 L (delayJet1 u τ t))
    (hLp : ContDiffAt ℝ 2 L (delayJet1 u τ (t + τ)))
    (hup : DifferentiableAt ℝ u (t + τ)) (hu : DifferentiableAt ℝ u t)
    (hum : DifferentiableAt ℝ u (t - τ))
    (hvp : DifferentiableAt ℝ (deriv u) (t + τ)) (hv : DifferentiableAt ℝ (deriv u) t)
    (hvm : DifferentiableAt ℝ (deriv u) (t - τ)) :
    localExtremalCurve X L τ u t =
      localExtremalJet X L (delayJet1 u τ t) (delayJet1 u τ (t + τ))
        (deriv (deriv u) (t + τ)) (deriv (deriv u) t) (deriv (deriv u) (t - τ)) := by
  rw [localExtremalCurve_def, localExtremalJet_def,
    horizCurve_eq_horizJet hL hLp hup hu hum hvp hv hvm,
    elsgoltsCurve_eq_elsgoltsJet hL hLp hup hu hum hvp hv hvm]
  simp [delayJet1_def]

end Papers.arxiv_2302_05589
