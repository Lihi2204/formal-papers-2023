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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Papers.arxiv_2310_05533.LagrangeTop
public import Papers.arxiv_2310_05533.PainleveV
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Lift

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# The Confluent Heun Equation, Algebraic $P_V$, and Quantisation

Formalization of Section 5 (`eqn:Heun`, `eqn:Hamz`, `eqn:PVz`, and the time-dependent
Schrödinger equation) of Holger R. Dullin, *"The Lagrange top and the fifth Painlevé equation"*
(`arXiv:2310.05533v1`), under standard Lean axioms.

## Main declarations

- **Confluent Heun (`eqn:Heun`)**: `confluentHeunTrigOp`, `confluentHeunTrigOpComplex`,
  `confluentHeunTrigOpC`, `confluentHeunAlgOp`, `confluentHeunAlgOpComplex`,
  `IsConfluentHeunTrigEigenfn`, `IsConfluentHeunAlgEigenfn`, `confluentHeunTrigOp_comp_cos`,
  `isConfluentHeunTrigEigenfn_comp_cos_iff`, `confluentHeunAlgOp_indicial_neg_one`,
  `indicialPolyNegOne_eq_zero_iff`, `confluentHeunAlgOp_indicial_pos_one`,
  `indicialPolyPosOne_eq_zero_iff`.
- **Canonical $(z, p_z)$ lift (`eqn:Hamz`)**: `thetaCosDiffeomorph`,
  `thetaToZCotangentDiffeomorph`, `mpullback_thetaToZCotangentDiffeomorph_liouvilleForm`,
  `mpullback_thetaToZCotangentDiffeomorph_symplecticForm`,
  `thetaToZCotangentDiffeomorph_momentum_eq`, `lagrangeTopZHam`, `lagrangeTopRoundZHam`,
  `lagrangeTopZHam_comp_cos`.
- **Möbius map $w = -(1 + z)/(1 - z)$**: `mobiusZToW`, `mobiusWToZ`, `mobiusZToWComplex`,
  `mobiusWToZComplex`, `mobiusZToW_mobiusWToZ`, `mobiusWToZ_mobiusZToW`,
  `mapsTo_mobiusZToW_Ioo`, `mapsTo_mobiusWToZ_Iio`, `bijOn_mobiusZToW_Ioo_Iio`,
  `tendsto_mobiusZToW_neg_one`, `tendsto_mobiusZToW_pos_one`, `mobiusZToW_cos_eq_neg_cot_sq`.
- **Algebraic $P_V$ (`eqn:PVz`)**: `zPainleveVRHS`, `IsZPainleveVOn`,
  `isZPainleveVOn_iff_deriv_deriv_eq`, `zPainleveVHam`, `zPainleveVHam_eq_lagrangeTopRoundZHam`,
  `isZPainleveVOn_iff_zHamiltonian`, `isZPainleveVOn_cos_iff_isTrigPainleveVOn`,
  `IsTrigPainleveVOn.isZPainleveVOn_cos`, `isModifiedPainleveVOn_mobius_iff_isZPainleveVOn`,
  `isZPainleveVOn_mobiusWToZ_iff_isModifiedPainleveVOn`,
  `IsZPainleveVOn.isModifiedPainleveVOn_mobiusZToW`, `printedZPainleveVDivRHS`,
  `printed_PVz_rhs_sub_exact`, `zPainleveV_tanh_exp_witness`, `printed_PVz_fails_on_trig_sol`.
- **Schrödinger PDE & witnesses**: `IsTimeDepConfluentHeunSchrodingerOn`,
  `isTimeDepConfluentHeunSchrodingerOn_of_eigenfn`, `schrodinger_nondegenerate_witness`,
  `schrodinger_nonzero_momenta_witness`, `zPainleveV_nondegenerate_witness`.

## Source correspondence & errata

Matches Section 5 of `PainleveLagrange.tex` (`arXiv:2310.05533v1`).
In `eqn:PVz`, the printed formula writes $-\gamma e^\tau - \frac{1}{2}\delta e^{2\tau} z$ in
place of $+\frac{1}{2}\gamma e^\tau + \frac{1}{2}\delta e^{2\tau} z$; this module formalizes the
exact equation derived from $z = \cos\theta$ and $w = -(1+z)/(1-z)$ and records an explicit
counterexample witness (`printed_PVz_fails_on_trig_sol`).
-/

@[expose] public section

namespace Papers.arxiv_2310_05533

open Filter Set
open scoped ContDiff Manifold Topology

private lemma sin_half_cos_half_ne_zero {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    Real.sin (θ / 2) ≠ 0 ∧ Real.cos (θ / 2) ≠ 0 := by
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [two_mul] using Real.sin_two_mul (θ / 2)
  rw [hs] at hsin; exact ⟨fun h ↦ hsin (by simp [h]), fun h ↦ hsin (by simp [h])⟩

private lemma cos_mem_Ioo {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    Real.cos θ ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hs := sq_pos_of_ne_zero (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'
  have hsq : Real.cos θ ^ 2 < 1 := by linarith [Real.sin_sq_add_cos_sq θ]
  exact abs_lt.mp ((sq_lt_one_iff_abs_lt_one (Real.cos θ)).mp hsq)

private lemma contDiffAt2_props {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (deriv f) x := by
  obtain ⟨U, hU, hcdU⟩ := hf.contDiffOn (m := 2) le_rfl (by decide)
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
  have hcdV := hcdU.mono hVU
  exact ⟨eventually_of_mem (hVopen.mem_nhds hxV) fun y hy ↦
      (hcdV.contDiffAt (hVopen.mem_nhds hy)).differentiableAt (by decide),
    ((hcdV.deriv_of_isOpen hVopen (by decide)).contDiffAt
      (hVopen.mem_nhds hxV)).differentiableAt one_ne_zero⟩

private lemma contDiffOn2_derivs {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 2 f s) :
    (∀ t ∈ s, DifferentiableAt ℝ f t) ∧ ∀ t ∈ s, DifferentiableAt ℝ (deriv f) t :=
  ⟨fun t ht ↦ (hf.contDiffAt (hs.mem_nhds ht)).differentiableAt (by decide),
   fun t ht ↦ ((hf.deriv_of_isOpen hs (by decide)).contDiffAt
     (hs.mem_nhds ht)).differentiableAt one_ne_zero⟩

private lemma rpow_sub_one_two {x : ℝ} (hx : 0 < x) (ρ : ℝ) :
    x ^ (ρ - 1) = x ^ ρ / x ∧ x ^ (ρ - 2) = x ^ ρ / x ^ 2 :=
  ⟨by rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one, div_eq_mul_inv],
   by rw [sub_eq_add_neg, Real.rpow_add hx, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
     Real.rpow_neg hx.le, Real.rpow_natCast, div_eq_mul_inv]⟩

/-! ### 1. Confluent Heun Differential Operators and Indicial Exponents (`eqn:Heun`) -/

section HeunOperators

/-- Trigonometric self-adjoint confluent Heun operator $L_{CH}$ on $\mathbb{R} \to \mathbb{R}$. -/
noncomputable def confluentHeunTrigOp (I₁ c d pPlus pMinus : ℝ) (ψ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  -(1 / Real.sin θ) * deriv (fun ϑ ↦ Real.sin ϑ * deriv ψ ϑ) θ +
    (pPlus ^ 2 / Real.cos (θ / 2) ^ 2 + pMinus ^ 2 / Real.sin (θ / 2) ^ 2 +
      2 * I₁ * c * Real.cos θ + 2 * I₁ * d * Real.cos θ ^ 2) * ψ θ

/-- Definitional expansion of `confluentHeunTrigOp`. -/
theorem confluentHeunTrigOp_def (I₁ c d pPlus pMinus : ℝ) (ψ : ℝ → ℝ) (θ : ℝ) :
    confluentHeunTrigOp I₁ c d pPlus pMinus ψ θ = -(1 / Real.sin θ) *
      deriv (fun ϑ ↦ Real.sin ϑ * deriv ψ ϑ) θ + (pPlus ^ 2 / Real.cos (θ / 2) ^ 2 +
        pMinus ^ 2 / Real.sin (θ / 2) ^ 2 + 2 * I₁ * c * Real.cos θ +
        2 * I₁ * d * Real.cos θ ^ 2) * ψ θ := rfl

/-- Second-order expansion of `confluentHeunTrigOp` away from $\sin\theta = 0$. -/
theorem confluentHeunTrigOp_eq {I₁ c d pPlus pMinus : ℝ} {ψ : ℝ → ℝ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hψ' : DifferentiableAt ℝ (deriv ψ) θ) :
    confluentHeunTrigOp I₁ c d pPlus pMinus ψ θ = -deriv (deriv ψ) θ -
      (Real.cos θ / Real.sin θ) * deriv ψ θ + (pPlus ^ 2 / Real.cos (θ / 2) ^ 2 +
        pMinus ^ 2 / Real.sin (θ / 2) ^ 2 + 2 * I₁ * c * Real.cos θ +
        2 * I₁ * d * Real.cos θ ^ 2) * ψ θ := by
  rw [confluentHeunTrigOp_def, ((Real.hasDerivAt_sin θ).fun_mul hψ'.hasDerivAt).deriv]
  field_simp [hsin]; ring

/-- Complex holomorphic trigonometric confluent Heun operator on $\mathbb{C} \to \mathbb{C}$. -/
noncomputable def confluentHeunTrigOpComplex (I₁ c d pPlus pMinus : ℂ) (ψ : ℂ → ℂ) (θ : ℂ) :
    ℂ :=
  -(1 / Complex.sin θ) * deriv (fun ϑ ↦ Complex.sin ϑ * deriv ψ ϑ) θ +
    (pPlus ^ 2 / Complex.cos (θ / 2) ^ 2 + pMinus ^ 2 / Complex.sin (θ / 2) ^ 2 +
      2 * I₁ * c * Complex.cos θ + 2 * I₁ * d * Complex.cos θ ^ 2) * ψ θ

/-- Definitional expansion of `confluentHeunTrigOpComplex`. -/
theorem confluentHeunTrigOpComplex_def (I₁ c d pPlus pMinus : ℂ) (ψ : ℂ → ℂ) (θ : ℂ) :
    confluentHeunTrigOpComplex I₁ c d pPlus pMinus ψ θ = -(1 / Complex.sin θ) *
      deriv (fun ϑ ↦ Complex.sin ϑ * deriv ψ ϑ) θ + (pPlus ^ 2 / Complex.cos (θ / 2) ^ 2 +
        pMinus ^ 2 / Complex.sin (θ / 2) ^ 2 + 2 * I₁ * c * Complex.cos θ +
        2 * I₁ * d * Complex.cos θ ^ 2) * ψ θ := rfl

/-- Second-order expansion of `confluentHeunTrigOpComplex` away from $\sin\theta = 0$. -/
theorem confluentHeunTrigOpComplex_eq {I₁ c d pPlus pMinus : ℂ} {ψ : ℂ → ℂ} {θ : ℂ}
    (hsin : Complex.sin θ ≠ 0) (hψ' : DifferentiableAt ℂ (deriv ψ) θ) :
    confluentHeunTrigOpComplex I₁ c d pPlus pMinus ψ θ = -deriv (deriv ψ) θ -
      (Complex.cos θ / Complex.sin θ) * deriv ψ θ + (pPlus ^ 2 / Complex.cos (θ / 2) ^ 2 +
        pMinus ^ 2 / Complex.sin (θ / 2) ^ 2 + 2 * I₁ * c * Complex.cos θ +
        2 * I₁ * d * Complex.cos θ ^ 2) * ψ θ := by
  rw [confluentHeunTrigOpComplex_def, ((Complex.hasDerivAt_sin θ).fun_mul hψ'.hasDerivAt).deriv]
  field_simp [hsin]; ring

/-- Real-variable trigonometric confluent Heun operator on $\psi : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def confluentHeunTrigOpC (I₁ c d pPlus pMinus : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) : ℂ :=
  -((1 / (Real.sin θ : ℂ)) * deriv (fun ϑ : ℝ ↦ (Real.sin ϑ : ℂ) * deriv ψ ϑ) θ) +
    ((pPlus ^ 2 / Real.cos (θ / 2) ^ 2 + pMinus ^ 2 / Real.sin (θ / 2) ^ 2 +
      2 * I₁ * c * Real.cos θ + 2 * I₁ * d * Real.cos θ ^ 2 : ℝ) : ℂ) * ψ θ

/-- Definitional expansion of `confluentHeunTrigOpC`. -/
theorem confluentHeunTrigOpC_def (I₁ c d pPlus pMinus : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) :
    confluentHeunTrigOpC I₁ c d pPlus pMinus ψ θ = -((1 / (Real.sin θ : ℂ)) *
      deriv (fun ϑ : ℝ ↦ (Real.sin ϑ : ℂ) * deriv ψ ϑ) θ) + ((pPlus ^ 2 / Real.cos (θ / 2) ^ 2 +
        pMinus ^ 2 / Real.sin (θ / 2) ^ 2 + 2 * I₁ * c * Real.cos θ +
        2 * I₁ * d * Real.cos θ ^ 2 : ℝ) : ℂ) * ψ θ := rfl

/-- Linearity of `confluentHeunTrigOpC` on scalar multiples $\alpha \cdot \psi(\theta)$. -/
theorem confluentHeunTrigOpC_const_mul_ofReal (I₁ c d pPlus pMinus : ℝ) (α : ℂ)
    {ψ : ℝ → ℝ} {θ : ℝ} (hsin : Real.sin θ ≠ 0) (hcd : ContDiffAt ℝ 2 ψ θ) :
    confluentHeunTrigOpC I₁ c d pPlus pMinus (fun ϑ ↦ α * (ψ ϑ : ℂ)) θ =
      α * (confluentHeunTrigOp I₁ c d pPlus pMinus ψ θ : ℂ) := by
  obtain ⟨hψ_ev, hψ'⟩ := contDiffAt2_props hcd
  have hd_eq : deriv (fun ϑ : ℝ ↦ α * (ψ ϑ : ℂ)) =ᶠ[𝓝 θ]
      fun ϑ ↦ α * ((deriv ψ ϑ : ℝ) : ℂ) :=
    hψ_ev.mono fun _ hϑ ↦ (hϑ.hasDerivAt.ofReal_comp.const_mul α).deriv
  have hd2 : HasDerivAt (fun ϑ : ℝ ↦ (Real.sin ϑ : ℂ) * ((deriv ψ ϑ : ℝ) : ℂ))
      ((Real.cos θ : ℂ) * ((deriv ψ θ : ℝ) : ℂ) +
        (Real.sin θ : ℂ) * ((deriv (deriv ψ) θ : ℝ) : ℂ)) θ :=
    (Real.hasDerivAt_sin θ).ofReal_comp.fun_mul hψ'.hasDerivAt.ofReal_comp
  have hev : (fun ϑ : ℝ ↦ (Real.sin ϑ : ℂ) * deriv (fun x ↦ α * (ψ x : ℂ)) ϑ) =ᶠ[𝓝 θ]
      fun ϑ ↦ α * ((Real.sin ϑ : ℂ) * ((deriv ψ ϑ : ℝ) : ℂ)) :=
    hd_eq.mono fun _ hϑ ↦ by dsimp only; rw [hϑ]; ring
  rw [confluentHeunTrigOpC_def, hev.deriv_eq, (hd2.const_mul α).deriv,
    confluentHeunTrigOp_eq hsin hψ']
  have hsinC : Complex.sin (θ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.mpr hsin
  push_cast; field_simp [hsinC]; ring

/-- Algebraic confluent Heun differential operator $L_{CH}$ in $z = \cos\theta$. -/
noncomputable def confluentHeunAlgOp (I₁ c d pPlus pMinus : ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  -deriv (fun ζ ↦ (1 - ζ ^ 2) * deriv u ζ) z + (2 * pPlus ^ 2 / (1 + z) +
    2 * pMinus ^ 2 / (1 - z) + 2 * I₁ * c * z + 2 * I₁ * d * z ^ 2) * u z

/-- Definitional expansion of `confluentHeunAlgOp`. -/
theorem confluentHeunAlgOp_def (I₁ c d pPlus pMinus : ℝ) (u : ℝ → ℝ) (z : ℝ) :
    confluentHeunAlgOp I₁ c d pPlus pMinus u z = -deriv (fun ζ ↦ (1 - ζ ^ 2) * deriv u ζ) z +
      (2 * pPlus ^ 2 / (1 + z) + 2 * pMinus ^ 2 / (1 - z) + 2 * I₁ * c * z +
        2 * I₁ * d * z ^ 2) * u z := rfl

/-- Second-order expansion of `confluentHeunAlgOp`. -/
theorem confluentHeunAlgOp_eq {I₁ c d pPlus pMinus : ℝ} {u : ℝ → ℝ} {z : ℝ}
    (hu' : DifferentiableAt ℝ (deriv u) z) :
    confluentHeunAlgOp I₁ c d pPlus pMinus u z = -(1 - z ^ 2) * deriv (deriv u) z +
      2 * z * deriv u z + (2 * pPlus ^ 2 / (1 + z) + 2 * pMinus ^ 2 / (1 - z) +
        2 * I₁ * c * z + 2 * I₁ * d * z ^ 2) * u z := by
  have h1 : HasDerivAt (fun ζ : ℝ ↦ 1 - ζ ^ 2) (-2 * z) z :=
    ((hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_pow 2 z)).congr_deriv (by ring)
  rw [confluentHeunAlgOp_def, (h1.fun_mul hu'.hasDerivAt).deriv]; ring

/-- Complex holomorphic algebraic confluent Heun operator on $\mathbb{C} \to \mathbb{C}$. -/
noncomputable def confluentHeunAlgOpComplex (I₁ c d pPlus pMinus : ℂ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  -deriv (fun ζ ↦ (1 - ζ ^ 2) * deriv u ζ) z + (2 * pPlus ^ 2 / (1 + z) +
    2 * pMinus ^ 2 / (1 - z) + 2 * I₁ * c * z + 2 * I₁ * d * z ^ 2) * u z

/-- Definitional expansion of `confluentHeunAlgOpComplex`. -/
theorem confluentHeunAlgOpComplex_def (I₁ c d pPlus pMinus : ℂ) (u : ℂ → ℂ) (z : ℂ) :
    confluentHeunAlgOpComplex I₁ c d pPlus pMinus u z =
      -deriv (fun ζ ↦ (1 - ζ ^ 2) * deriv u ζ) z + (2 * pPlus ^ 2 / (1 + z) +
        2 * pMinus ^ 2 / (1 - z) + 2 * I₁ * c * z + 2 * I₁ * d * z ^ 2) * u z := rfl

/-- Second-order expansion of `confluentHeunAlgOpComplex`. -/
theorem confluentHeunAlgOpComplex_eq {I₁ c d pPlus pMinus : ℂ} {u : ℂ → ℂ} {z : ℂ}
    (hu' : DifferentiableAt ℂ (deriv u) z) :
    confluentHeunAlgOpComplex I₁ c d pPlus pMinus u z = -(1 - z ^ 2) * deriv (deriv u) z +
      2 * z * deriv u z + (2 * pPlus ^ 2 / (1 + z) + 2 * pMinus ^ 2 / (1 - z) +
        2 * I₁ * c * z + 2 * I₁ * d * z ^ 2) * u z := by
  have hc : HasDerivAt (fun ζ : ℂ ↦ 1 - ζ ^ 2) (-2 * z) z :=
    ((hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_pow 2 z)).congr_deriv (by ring)
  rw [confluentHeunAlgOpComplex_def, (hc.fun_mul hu'.hasDerivAt).deriv]; ring

/-- Predicate asserting $\psi$ is a $C^2$ eigenfunction of `confluentHeunTrigOp` on `s`. -/
def IsConfluentHeunTrigEigenfn (I₁ c d pPlus pMinus lam : ℝ) (ψ : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ ContDiffOn ℝ 2 ψ s ∧ (∀ θ ∈ s, Real.sin θ ≠ 0) ∧
    ∀ θ ∈ s, confluentHeunTrigOp I₁ c d pPlus pMinus ψ θ = lam * ψ θ

/-- Definitional expansion of `IsConfluentHeunTrigEigenfn`. -/
theorem isConfluentHeunTrigEigenfn_def (I₁ c d pPlus pMinus lam : ℝ) (ψ : ℝ → ℝ) (s : Set ℝ) :
    IsConfluentHeunTrigEigenfn I₁ c d pPlus pMinus lam ψ s = (IsOpen s ∧ ContDiffOn ℝ 2 ψ s ∧
      (∀ θ ∈ s, Real.sin θ ≠ 0) ∧
      ∀ θ ∈ s, confluentHeunTrigOp I₁ c d pPlus pMinus ψ θ = lam * ψ θ) := rfl

/-- Characterization of `IsConfluentHeunTrigEigenfn`. -/
@[simp, grind =]
theorem isConfluentHeunTrigEigenfn_iff {I₁ c d pPlus pMinus lam : ℝ} {ψ : ℝ → ℝ} {s : Set ℝ} :
    IsConfluentHeunTrigEigenfn I₁ c d pPlus pMinus lam ψ s ↔ IsOpen s ∧ ContDiffOn ℝ 2 ψ s ∧
      (∀ θ ∈ s, Real.sin θ ≠ 0) ∧
      ∀ θ ∈ s, confluentHeunTrigOp I₁ c d pPlus pMinus ψ θ = lam * ψ θ := Iff.rfl

/-- Predicate asserting $u$ is a $C^2$ eigenfunction of `confluentHeunAlgOp` on `s`. -/
def IsConfluentHeunAlgEigenfn (I₁ c d pPlus pMinus lam : ℝ) (u : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ ContDiffOn ℝ 2 u s ∧ (∀ z ∈ s, z ≠ -1 ∧ z ≠ 1) ∧
    ∀ z ∈ s, confluentHeunAlgOp I₁ c d pPlus pMinus u z = lam * u z

/-- Definitional expansion of `IsConfluentHeunAlgEigenfn`. -/
theorem isConfluentHeunAlgEigenfn_def (I₁ c d pPlus pMinus lam : ℝ) (u : ℝ → ℝ) (s : Set ℝ) :
    IsConfluentHeunAlgEigenfn I₁ c d pPlus pMinus lam u s = (IsOpen s ∧ ContDiffOn ℝ 2 u s ∧
      (∀ z ∈ s, z ≠ -1 ∧ z ≠ 1) ∧
      ∀ z ∈ s, confluentHeunAlgOp I₁ c d pPlus pMinus u z = lam * u z) := rfl

/-- Characterization of `IsConfluentHeunAlgEigenfn`. -/
@[simp, grind =]
theorem isConfluentHeunAlgEigenfn_iff {I₁ c d pPlus pMinus lam : ℝ} {u : ℝ → ℝ} {s : Set ℝ} :
    IsConfluentHeunAlgEigenfn I₁ c d pPlus pMinus lam u s ↔ IsOpen s ∧ ContDiffOn ℝ 2 u s ∧
      (∀ z ∈ s, z ≠ -1 ∧ z ≠ 1) ∧
      ∀ z ∈ s, confluentHeunAlgOp I₁ c d pPlus pMinus u z = lam * u z := Iff.rfl

/-- **Chain-rule equivalence of confluent Heun operators:** `confluentHeunTrigOp` on $u \circ
\cos$ equals `confluentHeunAlgOp` on $u$ at $\cos\theta$. -/
theorem confluentHeunTrigOp_comp_cos {I₁ c d pPlus pMinus : ℝ} {u : ℝ → ℝ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hu : ContDiffAt ℝ 2 u (Real.cos θ)) :
    confluentHeunTrigOp I₁ c d pPlus pMinus (fun ϑ ↦ u (Real.cos ϑ)) θ =
      confluentHeunAlgOp I₁ c d pPlus pMinus u (Real.cos θ) := by
  obtain ⟨hu_ev, hu2⟩ := contDiffAt2_props hu
  have hder1 : ∀ᶠ ϑ in 𝓝 θ, HasDerivAt (fun x ↦ u (Real.cos x))
      (-Real.sin ϑ * deriv u (Real.cos ϑ)) ϑ :=
    (Real.continuous_cos.continuousAt.eventually hu_ev).mono fun ϑ hϑ ↦
      (hϑ.hasDerivAt.comp ϑ (Real.hasDerivAt_cos ϑ)).congr_deriv (by ring)
  have hder_eq : deriv (fun x ↦ u (Real.cos x)) =ᶠ[𝓝 θ]
      fun ϑ ↦ -Real.sin ϑ * deriv u (Real.cos ϑ) := hder1.mono fun _ h ↦ h.deriv
  have hder2 : HasDerivAt (fun ϑ ↦ -Real.sin ϑ * deriv u (Real.cos ϑ))
      (-Real.cos θ * deriv u (Real.cos θ) + Real.sin θ ^ 2 * deriv (deriv u) (Real.cos θ)) θ := by
    refine (((Real.hasDerivAt_sin θ).fun_neg).fun_mul
      (hu2.hasDerivAt.comp θ (Real.hasDerivAt_cos θ))).congr_deriv ?_
    dsimp only [Function.comp_apply]; ring
  rw [confluentHeunTrigOp_eq hsin (hder2.congr_of_eventuallyEq hder_eq).differentiableAt,
    confluentHeunAlgOp_eq hu2, hder_eq.self_of_nhds, hder_eq.deriv_eq, hder2.deriv]
  obtain ⟨hs2, hc2⟩ := sin_half_cos_half_ne_zero hsin
  have hcos2 : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    simpa [two_mul] using Real.cos_two_mul' (θ / 2)
  have hsq := Real.sin_sq_add_cos_sq (θ / 2)
  have hcos_half : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by linarith
  have hsin_half : Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := by linarith
  have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have h1p : 1 + Real.cos θ ≠ 0 := by nlinarith [hcos_half, sq_pos_of_ne_zero hc2]
  have h1m : 1 - Real.cos θ ≠ 0 := by nlinarith [hsin_half, sq_pos_of_ne_zero hs2]
  rw [hcos_half, hsin_half, hsin2]; field_simp [hsin, h1p, h1m]; ring

/-- **Eigenfunction equivalence on $(0, \pi)$:** $u \circ \cos$ is a trigonometric eigenfunction
on `s ⊆ (0, π)` iff $u$ is an algebraic eigenfunction on $\cos(s)$. -/
theorem isConfluentHeunTrigEigenfn_comp_cos_iff {I₁ c d pPlus pMinus lam : ℝ} {u : ℝ → ℝ}
    {s : Set ℝ} (hs : s ⊆ Set.Ioo 0 Real.pi) :
    IsConfluentHeunTrigEigenfn I₁ c d pPlus pMinus lam (fun ϑ ↦ u (Real.cos ϑ)) s ↔
      IsConfluentHeunAlgEigenfn I₁ c d pPlus pMinus lam u (Real.cos '' s) := by
  have himg_eq : Real.cos '' s = Set.Ioo (-1 : ℝ) 1 ∩ Real.arccos ⁻¹' s := by
    ext z; constructor
    · rintro ⟨θ, hθ, rfl⟩; refine ⟨cos_mem_Ioo (hs hθ).1 (hs hθ).2, ?_⟩
      change Real.arccos (Real.cos θ) ∈ s; rwa [Real.arccos_cos (hs hθ).1.le (hs hθ).2.le]
    · rintro ⟨hz, hmem⟩; exact ⟨Real.arccos z, hmem, Real.cos_arccos hz.1.le hz.2.le⟩
  have hpre_eq : s = Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' (Real.cos '' s) := by
    ext θ; refine ⟨fun hθ ↦ ⟨hs hθ, mem_image_of_mem _ hθ⟩, fun ⟨hθ, ⟨ϑ, hϑ, heq⟩⟩ ↦ ?_⟩
    have hinj : θ = ϑ := by
      rw [← Real.arccos_cos hθ.1.le hθ.2.le, ← Real.arccos_cos (hs hϑ).1.le (hs hϑ).2.le, heq]
    exact hinj ▸ hϑ
  constructor
  · intro hψ
    have hopen_img : IsOpen (Real.cos '' s) := by
      rw [himg_eq]; exact isOpen_Ioo.inter (hψ.1.preimage Real.continuous_arccos)
    have hcd_img : ContDiffOn ℝ 2 u (Real.cos '' s) := by
      have hsub : Real.cos '' s ⊆ {-1, 1}ᶜ := by
        rintro _ ⟨θ, hθ, rfl⟩; have hI := cos_mem_Ioo (hs hθ).1 (hs hθ).2
        rintro (h | h) <;> rw [h] at hI <;> linarith [hI.1, hI.2]
      refine (hψ.2.1.comp (Real.contDiffOn_arccos.mono hsub) fun z ⟨θ, hθ, hz⟩ ↦ ?_).congr
        fun z ⟨θ, hθ, hz⟩ ↦ ?_
      · subst hz; simpa [Real.arccos_cos (hs hθ).1.le (hs hθ).2.le] using hθ
      · subst hz; dsimp only [Function.comp_apply]
        rw [Real.arccos_cos (hs hθ).1.le (hs hθ).2.le]
    refine ⟨hopen_img, hcd_img, fun _ ⟨θ, hθ, hz⟩ ↦ hz ▸
      ⟨(cos_mem_Ioo (hs hθ).1 (hs hθ).2).1.ne', (cos_mem_Ioo (hs hθ).1 (hs hθ).2).2.ne⟩,
      fun _ ⟨θ, hθ, hz⟩ ↦ hz ▸ ?_⟩
    rw [← confluentHeunTrigOp_comp_cos (hψ.2.2.1 θ hθ)
      (hcd_img.contDiffAt (hopen_img.mem_nhds (mem_image_of_mem _ hθ)))]
    exact hψ.2.2.2 θ hθ
  · intro hu
    refine ⟨by rw [hpre_eq]; exact isOpen_Ioo.inter (hu.1.preimage Real.continuous_cos),
      hu.2.1.comp Real.contDiff_cos.contDiffOn (fun _ hθ ↦ mem_image_of_mem _ hθ),
      fun θ hθ ↦ (Real.sin_pos_of_pos_of_lt_pi (hs hθ).1 (hs hθ).2).ne', fun θ hθ ↦ ?_⟩
    rw [confluentHeunTrigOp_comp_cos (Real.sin_pos_of_pos_of_lt_pi (hs hθ).1 (hs hθ).2).ne'
      (hu.2.1.contDiffAt (hu.1.mem_nhds (mem_image_of_mem _ hθ)))]
    exact hu.2.2.2 _ (mem_image_of_mem _ hθ)

/-- **Frobenius indicial identity at $z = -1$** for $u(z) = (1 + z)^\rho$ on $(-1, 1)$. -/
theorem confluentHeunAlgOp_indicial_neg_one (I₁ c d pPlus pMinus lam ρ : ℝ) {z : ℝ}
    (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    (1 - z ^ 2) *
        (confluentHeunAlgOp I₁ c d pPlus pMinus (fun ζ ↦ (1 + ζ) ^ ρ) z - lam * (1 + z) ^ ρ) =
      -((1 - z) ^ 2 * (ρ * (ρ - 1)) - 2 * z * (1 - z) * ρ - 2 * pPlus ^ 2 * (1 - z)) *
          (1 + z) ^ ρ + (1 - z ^ 2) *
          (2 * pMinus ^ 2 / (1 - z) + 2 * I₁ * c * z + 2 * I₁ * d * z ^ 2 - lam) *
          (1 + z) ^ ρ := by
  have h1p : 0 < 1 + z := by linarith [hz.1]
  have h1m : 1 - z ≠ 0 := by linarith [hz.2]
  have hu' : deriv (fun x ↦ (1 + x) ^ ρ) =ᶠ[𝓝 z] fun ζ ↦ ρ * (1 + ζ) ^ (ρ - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds (by linarith [hz.1] : (-1 : ℝ) < z)] with ζ hζ
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 ζ :=
      ((hasDerivAt_const ζ (1 : ℝ)).fun_add (hasDerivAt_id ζ)).congr_deriv (by ring)
    have hζ' : 1 + ζ ≠ 0 := by linarith [Set.mem_Ioi.mp hζ]
    exact (((Real.hasDerivAt_rpow_const (Or.inl hζ')).comp ζ hlin).deriv).trans (by ring)
  have hd2 : HasDerivAt (fun ζ ↦ ρ * (1 + ζ) ^ (ρ - 1)) (ρ * (ρ - 1) * (1 + z) ^ (ρ - 2)) z := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 z :=
      ((hasDerivAt_const z (1 : ℝ)).fun_add (hasDerivAt_id z)).congr_deriv (by ring)
    refine (((Real.hasDerivAt_rpow_const (Or.inl h1p.ne')).comp z hlin).const_mul ρ).congr_deriv
      ?_
    rw [show ρ - 1 - 1 = ρ - 2 by ring]; ring
  obtain ⟨hr1, hr2⟩ := rpow_sub_one_two h1p ρ
  rw [confluentHeunAlgOp_eq (hd2.congr_of_eventuallyEq hu').differentiableAt,
    hu'.self_of_nhds, hu'.deriv_eq, hd2.deriv]
  dsimp only; rw [hr1, hr2]; field_simp [h1p.ne', h1m]; ring

/-- Scaled indicial polynomial at $z = -1$ is $-4(\rho^2 - p_+^2)$, with roots $\pm p_+$. -/
theorem indicialPolyNegOne_eq_zero_iff (pPlus ρ : ℝ) :
    -((1 - (-1 : ℝ)) ^ 2 * (ρ * (ρ - 1)) - 2 * (-1) * (1 - (-1)) * ρ -
        2 * pPlus ^ 2 * (1 - (-1))) = 0 ↔ ρ = pPlus ∨ ρ = -pPlus := by
  rw [show -((1 - (-1 : ℝ)) ^ 2 * (ρ * (ρ - 1)) - 2 * (-1) * (1 - (-1)) * ρ -
      2 * pPlus ^ 2 * (1 - (-1))) = -4 * ((ρ - pPlus) * (ρ + pPlus)) by ring]
  simp [sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- **Frobenius indicial identity at $z = 1$** for $u(z) = (1 - z)^\rho$ on $(-1, 1)$. -/
theorem confluentHeunAlgOp_indicial_pos_one (I₁ c d pPlus pMinus lam ρ : ℝ) {z : ℝ}
    (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    (1 - z ^ 2) *
        (confluentHeunAlgOp I₁ c d pPlus pMinus (fun ζ ↦ (1 - ζ) ^ ρ) z - lam * (1 - z) ^ ρ) =
      -((1 + z) ^ 2 * (ρ * (ρ - 1)) + 2 * z * (1 + z) * ρ - 2 * pMinus ^ 2 * (1 + z)) *
          (1 - z) ^ ρ + (1 - z ^ 2) *
          (2 * pPlus ^ 2 / (1 + z) + 2 * I₁ * c * z + 2 * I₁ * d * z ^ 2 - lam) *
          (1 - z) ^ ρ := by
  have h1m : 0 < 1 - z := by linarith [hz.2]
  have h1p : 1 + z ≠ 0 := by linarith [hz.1]
  have hu' : deriv (fun x ↦ (1 - x) ^ ρ) =ᶠ[𝓝 z] fun ζ ↦ -ρ * (1 - ζ) ^ (ρ - 1) := by
    filter_upwards [isOpen_Iio.mem_nhds (by linarith [hz.2] : z < (1 : ℝ))] with ζ hζ
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) ζ :=
      ((hasDerivAt_const ζ (1 : ℝ)).fun_sub (hasDerivAt_id ζ)).congr_deriv (by ring)
    have hζ' : 1 - ζ ≠ 0 := by linarith [Set.mem_Iio.mp hζ]
    exact (((Real.hasDerivAt_rpow_const (Or.inl hζ')).comp ζ hlin).deriv).trans (by ring)
  have hd2 : HasDerivAt (fun ζ ↦ -ρ * (1 - ζ) ^ (ρ - 1)) (ρ * (ρ - 1) * (1 - z) ^ (ρ - 2)) z := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) z :=
      ((hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id z)).congr_deriv (by ring)
    refine (((Real.hasDerivAt_rpow_const (Or.inl h1m.ne')).comp z hlin).const_mul (-ρ)).congr_deriv
      ?_
    rw [show ρ - 1 - 1 = ρ - 2 by ring]; ring
  obtain ⟨hr1, hr2⟩ := rpow_sub_one_two h1m ρ
  rw [confluentHeunAlgOp_eq (hd2.congr_of_eventuallyEq hu').differentiableAt,
    hu'.self_of_nhds, hu'.deriv_eq, hd2.deriv]
  dsimp only; rw [hr1, hr2]; field_simp [h1m.ne', h1p]; ring

/-- Scaled indicial polynomial at $z = 1$ is $-4(\rho^2 - p_-^2)$, with roots $\pm p_-$. -/
theorem indicialPolyPosOne_eq_zero_iff (pMinus ρ : ℝ) :
    -((1 + (1 : ℝ)) ^ 2 * (ρ * (ρ - 1)) + 2 * 1 * (1 + 1) * ρ - 2 * pMinus ^ 2 * (1 + 1)) = 0 ↔
      ρ = pMinus ∨ ρ = -pMinus := by
  rw [show -((1 + (1 : ℝ)) ^ 2 * (ρ * (ρ - 1)) + 2 * 1 * (1 + 1) * ρ -
      2 * pMinus ^ 2 * (1 + 1)) = -4 * ((ρ - pMinus) * (ρ + pMinus)) by ring]
  simp [sub_eq_zero, add_eq_zero_iff_eq_neg]

end HeunOperators

/-! ### 2. Canonical Transformation $(\theta, p_\theta) \mapsto (z, p_z)$ (`eqn:Hamz`) -/

section CanonicalTransform

/-- Smooth diffeomorphism $\theta \mapsto \cos\theta$ between $(0, \pi)$ and $(-1, 1)$. -/
noncomputable def thetaCosDiffeomorph :
    (⟨Set.Ioo (0 : ℝ) Real.pi, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯
      (⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) where
  toFun θ := ⟨Real.cos θ.1, by
    have hs := sq_pos_of_ne_zero (Real.sin_pos_of_pos_of_lt_pi θ.2.1 θ.2.2).ne'
    have hsq : Real.cos θ.1 ^ 2 < 1 := by linarith [Real.sin_sq_add_cos_sq θ.1]
    exact abs_lt.mp ((sq_lt_one_iff_abs_lt_one (Real.cos θ.1)).mp hsq)⟩
  invFun z := ⟨Real.arccos z.1, Real.arccos_pos.mpr z.2.2, Real.arccos_lt_pi.mpr z.2.1⟩
  left_inv θ := Subtype.ext (Real.arccos_cos θ.2.1.le θ.2.2.le)
  right_inv z := Subtype.ext (Real.cos_arccos z.2.1.le z.2.2.le)
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
    (Real.contDiff_cos.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp fun z ↦
    (contMDiffAt_iff_contDiffAt.mpr
      (Real.contDiffAt_arccos z.2.1.ne' z.2.2.ne)).comp z contMDiff_subtype_val.contMDiffAt

/-- Forward map of `thetaCosDiffeomorph` evaluates to $\cos\theta$. -/
@[simp, grind =]
theorem thetaCosDiffeomorph_apply
    (θ : (⟨Set.Ioo (0 : ℝ) Real.pi, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) :
    (thetaCosDiffeomorph θ).1 = Real.cos θ.1 := rfl

/-- Inverse map of `thetaCosDiffeomorph` evaluates to $\arccos z$. -/
@[simp, grind =]
theorem thetaCosDiffeomorph_symm_apply
    (z : (⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) :
    (thetaCosDiffeomorph.symm z).1 = Real.arccos z.1 := rfl

/-- Differential of `thetaCosDiffeomorph` scales tangent vectors by $-\sin\theta$. -/
theorem mfderiv_thetaCosDiffeomorph
    (θ : (⟨Set.Ioo (0 : ℝ) Real.pi, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
    (v : TangentSpace 𝓘(ℝ) θ) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) thetaCosDiffeomorph θ v = (-Real.sin θ.1) • v := by
  have h1 := (TauCeti.Manifold.mfderiv_subtype_val_comp_apply
    (J := 𝓘(ℝ)) (I := 𝓘(ℝ)) (M := ℝ) (U := ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩)
    (f := ⇑thetaCosDiffeomorph) (x := θ) v).symm
  have h2 : (Subtype.val ∘ ⇑thetaCosDiffeomorph) = Real.cos ∘ Subtype.val := rfl
  rw [h1, h2, TauCeti.Manifold.mfderiv_comp_subtype_val_apply
    (J := 𝓘(ℝ)) (I := 𝓘(ℝ)) (N := ℝ) (U := ⟨Set.Ioo (0 : ℝ) Real.pi, isOpen_Ioo⟩)]
  have hd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) Real.cos θ.1
      ((-Real.sin θ.1) • ContinuousLinearMap.id ℝ ℝ) :=
    ((Real.hasDerivAt_cos θ.1).hasFDerivAt.congr_fderiv (by ext; simp)).hasMFDerivAt
  rw [hd.mfderiv]; rfl

/-- Canonical cotangent-lift diffeomorphism $T^*(0, \pi) \to T^*(-1, 1)$. -/
noncomputable def thetaToZCotangentDiffeomorph :
    TauCeti.CotangentBundle 𝓘(ℝ)
        (⟨Set.Ioo (0 : ℝ) Real.pi, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ≃ₘ⟮
        𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ), 𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)⟯
      TauCeti.CotangentBundle 𝓘(ℝ)
        (⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) :=
  thetaCosDiffeomorph.cotangent

/-- Definitional expansion of `thetaToZCotangentDiffeomorph`. -/
theorem thetaToZCotangentDiffeomorph_def :
    thetaToZCotangentDiffeomorph = thetaCosDiffeomorph.cotangent := rfl

/-- `thetaToZCotangentDiffeomorph` preserves the tautological Liouville one-form. -/
theorem mpullback_thetaToZCotangentDiffeomorph_liouvilleForm :
    TauCeti.SmoothForm.mpullback thetaToZCotangentDiffeomorph
        thetaToZCotangentDiffeomorph.contMDiff
        (TauCeti.CotangentBundle.liouvilleForm 𝓘(ℝ)
          (⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) =
      TauCeti.CotangentBundle.liouvilleForm 𝓘(ℝ)
        (⟨Set.Ioo (0 : ℝ) Real.pi, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) :=
  thetaCosDiffeomorph.mpullback_cotangent_liouvilleForm

/-- `thetaToZCotangentDiffeomorph` preserves the canonical symplectic two-form. -/
theorem mpullback_thetaToZCotangentDiffeomorph_symplecticForm :
    TauCeti.SmoothForm.mpullback thetaToZCotangentDiffeomorph
        thetaToZCotangentDiffeomorph.contMDiff
        (TauCeti.CotangentBundle.symplecticForm 𝓘(ℝ)
          (⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) =
      TauCeti.CotangentBundle.symplecticForm 𝓘(ℝ)
        (⟨Set.Ioo (0 : ℝ) Real.pi, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) :=
  thetaCosDiffeomorph.mpullback_cotangent_symplecticForm

/-- Fiber momentum transformation law $p_\theta = -\sin\theta \, p_z$. -/
theorem thetaToZCotangentDiffeomorph_momentum_eq
    (w : TauCeti.CotangentBundle 𝓘(ℝ)
      (⟨Set.Ioo (0 : ℝ) Real.pi, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) :
    w.2 (1 : ℝ) = -Real.sin (w.proj : ℝ) * (thetaToZCotangentDiffeomorph w).2 (1 : ℝ) := by
  let v : TangentSpace 𝓘(ℝ) w.proj := (1 : ℝ)
  have hpair := thetaCosDiffeomorph.cotangent_snd_apply_mfderiv w v
  have hdiff := mfderiv_thetaCosDiffeomorph w.proj v
  have hsmul :
      (thetaCosDiffeomorph.cotangent w).2 (mfderiv 𝓘(ℝ) 𝓘(ℝ) thetaCosDiffeomorph w.proj v) =
        (-Real.sin (w.proj : ℝ)) • (thetaCosDiffeomorph.cotangent w).2 (1 : ℝ) := by
    rw [hdiff]
    exact (thetaCosDiffeomorph.cotangent w).2.map_smul (-Real.sin (w.proj : ℝ)) (1 : ℝ)
  exact hpair.symm.trans (hsmul.trans (smul_eq_mul _ _))

/-- Full Lagrange-top Hamiltonian in canonical $(z, p_z)$ coordinates (`eqn:Hamz`). -/
noncomputable def lagrangeTopZHam (I₁ I₃ : ℝ) (U : ℝ → ℝ) (z p_z pPlus pMinus : ℝ) : ℝ :=
  (1 / (2 * I₁)) * ((1 - z ^ 2) * p_z ^ 2 + 2 * pPlus ^ 2 / (1 + z) +
      2 * pMinus ^ 2 / (1 - z)) + (1 / 2) * (1 / I₃ - 1 / I₁) * (pPlus - pMinus) ^ 2 + U z

/-- Evaluation formula for `lagrangeTopZHam`. -/
@[simp, grind =]
theorem lagrangeTopZHam_apply (I₁ I₃ : ℝ) (U : ℝ → ℝ) (z p_z pPlus pMinus : ℝ) :
    lagrangeTopZHam I₁ I₃ U z p_z pPlus pMinus =
      (1 / (2 * I₁)) * ((1 - z ^ 2) * p_z ^ 2 + 2 * pPlus ^ 2 / (1 + z) +
          2 * pMinus ^ 2 / (1 - z)) +
        (1 / 2) * (1 / I₃ - 1 / I₁) * (pPlus - pMinus) ^ 2 + U z := rfl

/-- Round-top $(z, p_z)$ Hamiltonian matching `eqn:Hamz` without the asymmetry constant. -/
noncomputable def lagrangeTopRoundZHam (I₁ : ℝ) (U : ℝ → ℝ) (z p_z pPlus pMinus : ℝ) : ℝ :=
  (1 / (2 * I₁)) * ((1 - z ^ 2) * p_z ^ 2 + 2 * pPlus ^ 2 / (1 + z) +
      2 * pMinus ^ 2 / (1 - z)) + U z

/-- Evaluation formula for `lagrangeTopRoundZHam`. -/
@[simp, grind =]
theorem lagrangeTopRoundZHam_apply (I₁ : ℝ) (U : ℝ → ℝ) (z p_z pPlus pMinus : ℝ) :
    lagrangeTopRoundZHam I₁ U z p_z pPlus pMinus =
      (1 / (2 * I₁)) * ((1 - z ^ 2) * p_z ^ 2 + 2 * pPlus ^ 2 / (1 + z) +
          2 * pMinus ^ 2 / (1 - z)) + U z := rfl

/-- Hamiltonian equivalence under $z = \cos\theta$, $p_\theta = -\sin\theta\, p_z$, and
$p_\varphi = p_+ + p_-$, $p_\psi = p_+ - p_-$. -/
theorem lagrangeTopZHam_comp_cos (I₁ I₃ : ℝ) (U : ℝ → ℝ) {θ : ℝ} (hsin : Real.sin θ ≠ 0)
    (p_z pPlus pMinus : ℝ) :
    lagrangeTopZHam I₁ I₃ U (Real.cos θ) p_z pPlus pMinus =
      lagrangeTopHam I₁ I₃ U θ ![pPlus + pMinus, -Real.sin θ * p_z, pPlus - pMinus] := by
  have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have h1sq : 1 - Real.cos θ ^ 2 ≠ 0 := hs2 ▸ pow_ne_zero 2 hsin
  have h1p : 1 + Real.cos θ ≠ 0 := fun h ↦ h1sq (by linear_combination (1 - Real.cos θ) * h)
  have h1m : 1 - Real.cos θ ≠ 0 := fun h ↦ h1sq (by linear_combination (1 + Real.cos θ) * h)
  simp only [lagrangeTopZHam_apply, lagrangeTopHam_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hp : (-Real.sin θ * p_z) ^ 2 = (1 - Real.cos θ ^ 2) * p_z ^ 2 := by rw [← hs2]; ring
  rw [hp, hs2]
  by_cases hI₁ : I₁ = 0
  · subst hI₁; simp
  · by_cases hI₃ : I₃ = 0
    · subst hI₃; field_simp [hI₁, h1p, h1m, h1sq]; ring
    · field_simp [hI₁, hI₃, h1p, h1m, h1sq]; ring

end CanonicalTransform

/-! ### 3. Möbius Transformation $w = -(1 + z) / (1 - z)$ -/

section MobiusTransform

/-- Real Möbius map $w = -(1 + z)/(1 - z)$ sending $(-1, 1)$ onto $(-\infty, 0)$. -/
noncomputable def mobiusZToW (z : ℝ) : ℝ := -(1 + z) / (1 - z)
/-- Evaluation formula for `mobiusZToW`. -/
@[simp, grind =] theorem mobiusZToW_apply (z : ℝ) : mobiusZToW z = -(1 + z) / (1 - z) := rfl
/-- Inverse real Möbius map $z = (w + 1)/(w - 1)$ sending $(-\infty, 0)$ onto $(-1, 1)$. -/
noncomputable def mobiusWToZ (w : ℝ) : ℝ := (w + 1) / (w - 1)
/-- Evaluation formula for `mobiusWToZ`. -/
@[simp, grind =] theorem mobiusWToZ_apply (w : ℝ) : mobiusWToZ w = (w + 1) / (w - 1) := rfl
/-- Complex Möbius map $w = -(1 + z)/(1 - z)$ on $\mathbb{C}$. -/
noncomputable def mobiusZToWComplex (z : ℂ) : ℂ := -(1 + z) / (1 - z)
/-- Evaluation formula for `mobiusZToWComplex`. -/
@[simp, grind =]
theorem mobiusZToWComplex_apply (z : ℂ) : mobiusZToWComplex z = -(1 + z) / (1 - z) := rfl
/-- Inverse complex Möbius map $z = (w + 1)/(w - 1)$ on $\mathbb{C}$. -/
noncomputable def mobiusWToZComplex (w : ℂ) : ℂ := (w + 1) / (w - 1)
/-- Evaluation formula for `mobiusWToZComplex`. -/
@[simp, grind =]
theorem mobiusWToZComplex_apply (w : ℂ) : mobiusWToZComplex w = (w + 1) / (w - 1) := rfl

/-- Left inverse identity `mobiusZToW (mobiusWToZ w) = w` for `w ≠ 1`. -/
theorem mobiusZToW_mobiusWToZ {w : ℝ} (hw : w ≠ 1) : mobiusZToW (mobiusWToZ w) = w := by
  simp only [mobiusZToW_apply, mobiusWToZ_apply]; field_simp [sub_ne_zero.mpr hw]; ring
/-- Right inverse identity `mobiusWToZ (mobiusZToW z) = z` for `z ≠ 1`. -/
theorem mobiusWToZ_mobiusZToW {z : ℝ} (hz : z ≠ 1) : mobiusWToZ (mobiusZToW z) = z := by
  simp only [mobiusZToW_apply, mobiusWToZ_apply]; field_simp [sub_ne_zero.mpr hz.symm]; ring
/-- Complex Möbius left inverse identity for `w ≠ 1`. -/
theorem mobiusZToWComplex_mobiusWToZComplex {w : ℂ} (hw : w ≠ 1) :
    mobiusZToWComplex (mobiusWToZComplex w) = w := by
  simp only [mobiusZToWComplex_apply, mobiusWToZComplex_apply]
  field_simp [sub_ne_zero.mpr hw]; ring
/-- Complex Möbius right inverse identity for `z ≠ 1`. -/
theorem mobiusWToZComplex_mobiusZToWComplex {z : ℂ} (hz : z ≠ 1) :
    mobiusWToZComplex (mobiusZToWComplex z) = z := by
  simp only [mobiusZToWComplex_apply, mobiusWToZComplex_apply]
  field_simp [sub_ne_zero.mpr hz.symm]; ring

/-- `mobiusZToW` maps $(-1, 1)$ into $(-\infty, 0)$. -/
theorem mapsTo_mobiusZToW_Ioo : Set.MapsTo mobiusZToW (Set.Ioo (-1 : ℝ) 1) (Set.Iio 0) := by
  intro z hz; rw [Set.mem_Iio, mobiusZToW_apply, div_neg_iff]
  exact Or.inr ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- `mobiusWToZ` maps $(-\infty, 0)$ into $(-1, 1)$. -/
theorem mapsTo_mobiusWToZ_Iio : Set.MapsTo mobiusWToZ (Set.Iio (0 : ℝ)) (Set.Ioo (-1) 1) := by
  intro w hw; have hw1 : w - 1 < 0 := by linarith [hw.out]
  exact ⟨by rw [mobiusWToZ_apply, lt_div_iff_of_neg hw1]; linarith [hw.out],
    by rw [mobiusWToZ_apply, div_lt_iff_of_neg hw1]; linarith⟩

/-- `mobiusZToW` is a bijection from $(-1, 1)$ onto $(-\infty, 0)$. -/
theorem bijOn_mobiusZToW_Ioo_Iio : Set.BijOn mobiusZToW (Set.Ioo (-1 : ℝ) 1) (Set.Iio 0) :=
  ⟨mapsTo_mobiusZToW_Ioo, fun _ h₁ _ h₂ heq ↦ by
    have h := congrArg mobiusWToZ heq
    rwa [mobiusWToZ_mobiusZToW h₁.2.ne, mobiusWToZ_mobiusZToW h₂.2.ne] at h,
    fun w hw ↦ ⟨mobiusWToZ w, mapsTo_mobiusWToZ_Iio hw,
      mobiusZToW_mobiusWToZ (ne_of_lt (lt_trans hw.out zero_lt_one))⟩⟩

/-- Boundary limit as $z \to (-1)^+$: $w = -(1 + z)/(1 - z) \to 0^-$. -/
theorem tendsto_mobiusZToW_neg_one : Filter.Tendsto mobiusZToW (𝓝[>] (-1 : ℝ)) (𝓝[<] 0) := by
  have hc : ContinuousAt mobiusZToW (-1) :=
    (continuousAt_const.add continuousAt_id).neg.div
      (continuousAt_const.sub continuousAt_id) (by norm_num)
  have hval : mobiusZToW (-1) = 0 := by simp [mobiusZToW_apply]
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (hval ▸ hc.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1)),
    self_mem_nhdsWithin] with z hz1 hzm
  exact mapsTo_mobiusZToW_Ioo ⟨hzm, hz1⟩

/-- Boundary limit as $z \to 1^-$: $w = -(1 + z)/(1 - z) \to -\infty$. -/
theorem tendsto_mobiusZToW_pos_one : Filter.Tendsto mobiusZToW (𝓝[<] (1 : ℝ)) Filter.atBot := by
  have h_den : Filter.Tendsto (fun z : ℝ ↦ 1 - z) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds |>.trans
        (by norm_num)) (eventually_nhdsWithin_of_forall fun _ hz ↦ sub_pos.mpr hz)
  have h_num : Filter.Tendsto (fun z : ℝ ↦ -(1 + z)) (𝓝[<] 1) (𝓝 (-2)) :=
    ((continuousAt_const.add continuousAt_id).neg.tendsto.mono_left nhdsWithin_le_nhds).trans
      (by norm_num)
  exact (h_num.neg_mul_atTop (by norm_num : (-2 : ℝ) < 0)
    (tendsto_inv_nhdsGT_zero.comp h_den)).congr fun z ↦ by simp [mobiusZToW_apply, div_eq_mul_inv]

/-- Equivalence with $w = -\cot^2(\theta / 2)$ when $z = \cos\theta$. -/
theorem mobiusZToW_cos_eq_neg_cot_sq {θ : ℝ} (hsin : Real.sin (θ / 2) ≠ 0) :
    mobiusZToW (Real.cos θ) = -(Real.cos (θ / 2) / Real.sin (θ / 2)) ^ 2 := by
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    simpa [two_mul] using Real.cos_two_mul' (θ / 2)
  have hid := Real.sin_sq_add_cos_sq (θ / 2)
  rw [mobiusZToW_apply, hcos,
    show 1 + (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2) = 2 * Real.cos (θ / 2) ^ 2 by
      linarith,
    show 1 - (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2) = 2 * Real.sin (θ / 2) ^ 2 by
      linarith]
  field_simp [hsin]

end MobiusTransform

/-! ### 4. Algebraic $z$-Form of $P_V$ (`eqn:PVz`) -/

section AlgebraicPainleveV

/-- Exact right-hand side of algebraic $z$-form of $P_V$ (`eqn:PVz`, scaled by $1 - z^2$). -/
noncomputable def zPainleveVRHS (kInfSq kZeroSq γ δ τ z z' : ℝ) : ℝ :=
  (1 - z ^ 2) * ((-z / (1 - z ^ 2) ^ 2) * z' ^ 2 + (-kZeroSq) / (1 + z) ^ 2 +
    kInfSq / (1 - z) ^ 2 + (1 / 2 : ℝ) * γ * Real.exp τ + (1 / 2 : ℝ) * δ * Real.exp (2 * τ) * z)

/-- Definitional expansion of `zPainleveVRHS`. -/
theorem zPainleveVRHS_def (kInfSq kZeroSq γ δ τ z z' : ℝ) :
    zPainleveVRHS kInfSq kZeroSq γ δ τ z z' = (1 - z ^ 2) * ((-z / (1 - z ^ 2) ^ 2) * z' ^ 2 +
      (-kZeroSq) / (1 + z) ^ 2 + kInfSq / (1 - z) ^ 2 + (1 / 2 : ℝ) * γ * Real.exp τ +
      (1 / 2 : ℝ) * δ * Real.exp (2 * τ) * z) := rfl

/-- Classical $C^2$ solution predicate for the algebraic $z$-form of $P_V$ on `s`. -/
def IsZPainleveVOn (kInfSq kZeroSq γ δ : ℝ) (z : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ ContDiffOn ℝ 2 z s ∧ (∀ τ ∈ s, z τ ∈ Set.Ioo (-1 : ℝ) 1) ∧
    ∀ τ ∈ s, (1 / (1 - z τ ^ 2)) * deriv (deriv z) τ =
      (-z τ / (1 - z τ ^ 2) ^ 2) * deriv z τ ^ 2 + (-kZeroSq) / (1 + z τ) ^ 2 +
        kInfSq / (1 - z τ) ^ 2 + (1 / 2 : ℝ) * γ * Real.exp τ +
        (1 / 2 : ℝ) * δ * Real.exp (2 * τ) * z τ

/-- Definitional expansion of `IsZPainleveVOn`. -/
theorem isZPainleveVOn_def (kInfSq kZeroSq γ δ : ℝ) (z : ℝ → ℝ) (s : Set ℝ) :
    IsZPainleveVOn kInfSq kZeroSq γ δ z s = (IsOpen s ∧ ContDiffOn ℝ 2 z s ∧
      (∀ τ ∈ s, z τ ∈ Set.Ioo (-1 : ℝ) 1) ∧ ∀ τ ∈ s, (1 / (1 - z τ ^ 2)) * deriv (deriv z) τ =
        (-z τ / (1 - z τ ^ 2) ^ 2) * deriv z τ ^ 2 + (-kZeroSq) / (1 + z τ) ^ 2 +
          kInfSq / (1 - z τ) ^ 2 + (1 / 2 : ℝ) * γ * Real.exp τ +
          (1 / 2 : ℝ) * δ * Real.exp (2 * τ) * z τ) := rfl

section ZAccessors
variable {kInfSq kZeroSq γ δ : ℝ} {z z₁ z₂ : ℝ → ℝ} {s t : Set ℝ}

/-- Characterization of `IsZPainleveVOn`. -/
@[simp, grind =]
theorem isZPainleveVOn_iff : IsZPainleveVOn kInfSq kZeroSq γ δ z s ↔ IsOpen s ∧
    ContDiffOn ℝ 2 z s ∧ (∀ τ ∈ s, z τ ∈ Set.Ioo (-1 : ℝ) 1) ∧ ∀ τ ∈ s,
      (1 / (1 - z τ ^ 2)) * deriv (deriv z) τ = (-z τ / (1 - z τ ^ 2) ^ 2) * deriv z τ ^ 2 +
        (-kZeroSq) / (1 + z τ) ^ 2 + kInfSq / (1 - z τ) ^ 2 + (1 / 2 : ℝ) * γ * Real.exp τ +
        (1 / 2 : ℝ) * δ * Real.exp (2 * τ) * z τ := Iff.rfl
/-- Openness of the domain of a local algebraic $z$-$P_V$ solution. -/
theorem IsZPainleveVOn.isOpen (hz : IsZPainleveVOn kInfSq kZeroSq γ δ z s) : IsOpen s := hz.1
/-- $C^2$ regularity of a local algebraic $z$-$P_V$ solution on `s`. -/
theorem IsZPainleveVOn.contDiffOn (hz : IsZPainleveVOn kInfSq kZeroSq γ δ z s) :
    ContDiffOn ℝ 2 z s := hz.2.1
/-- Values of a local algebraic $z$-$P_V$ solution lie in $(-1, 1)$. -/
theorem IsZPainleveVOn.mem_Ioo (hz : IsZPainleveVOn kInfSq kZeroSq γ δ z s) {τ : ℝ}
    (hτ : τ ∈ s) : z τ ∈ Set.Ioo (-1 : ℝ) 1 := hz.2.2.1 τ hτ
/-- Non-vanishing of $1 - z(\tau)^2$ on the domain of a local algebraic $z$-$P_V$ solution. -/
theorem IsZPainleveVOn.one_sub_sq_ne_zero (hz : IsZPainleveVOn kInfSq kZeroSq γ δ z s) {τ : ℝ}
    (hτ : τ ∈ s) : 1 - z τ ^ 2 ≠ 0 := by have h := hz.mem_Ioo hτ; nlinarith [h.1, h.2]
/-- Restriction of a local algebraic $z$-$P_V$ solution to an open subset. -/
theorem IsZPainleveVOn.mono (hz : IsZPainleveVOn kInfSq kZeroSq γ δ z t) (hst : s ⊆ t)
    (hs : IsOpen s) : IsZPainleveVOn kInfSq kZeroSq γ δ z s :=
  ⟨hs, hz.contDiffOn.mono hst, fun _ hτ ↦ hz.mem_Ioo (hst hτ), fun _ hτ ↦ hz.2.2.2 _ (hst hτ)⟩
/-- Congruence of `IsZPainleveVOn` under pointwise equality on `s`. -/
theorem IsZPainleveVOn.congr (hz : IsZPainleveVOn kInfSq kZeroSq γ δ z₁ s) (heq : EqOn z₁ z₂ s) :
    IsZPainleveVOn kInfSq kZeroSq γ δ z₂ s := by
  refine ⟨hz.isOpen, hz.contDiffOn.congr heq.symm, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · rw [← heq hτ]; exact hz.mem_Ioo hτ
  · have hnhds : z₁ =ᶠ[𝓝 τ] z₂ := eventuallyEq_of_mem (hz.isOpen.mem_nhds hτ) heq
    rw [← hnhds.deriv.deriv_eq, ← hnhds.deriv_eq, ← heq hτ]; exact hz.2.2.2 τ hτ
end ZAccessors

/-- Equivalence between `IsZPainleveVOn` and $z''(\tau) = \mathrm{zPainleveVRHS}(\dots)$. -/
theorem isZPainleveVOn_iff_deriv_deriv_eq {kInfSq kZeroSq γ δ : ℝ} {z : ℝ → ℝ} {s : Set ℝ} :
    IsZPainleveVOn kInfSq kZeroSq γ δ z s ↔
      IsOpen s ∧ ContDiffOn ℝ 2 z s ∧ (∀ τ ∈ s, z τ ∈ Set.Ioo (-1 : ℝ) 1) ∧
        ∀ τ ∈ s, deriv (deriv z) τ = zPainleveVRHS kInfSq kZeroSq γ δ τ (z τ) (deriv z τ) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hIoo ↦
    forall₂_congr fun τ hτ ↦ ?_
  have hne : 1 - z τ ^ 2 ≠ 0 := by have h := hIoo τ hτ; nlinarith [h.1, h.2]
  rw [zPainleveVRHS_def]
  exact ⟨fun h ↦ by rw [← h]; field_simp [hne], fun h ↦ by rw [h]; field_simp [hne]⟩

/-- Time-dependent Hamiltonian in $(z, p_z)$ coordinates. -/
noncomputable def zPainleveVHam (kInfSq kZeroSq γ δ τ z p_z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((1 - z ^ 2) * p_z ^ 2 - 2 * kZeroSq / (1 + z) - 2 * kInfSq / (1 - z)) -
    (1 / 2 : ℝ) * γ * Real.exp τ * z - (1 / 4 : ℝ) * δ * Real.exp (2 * τ) * z ^ 2

/-- Definitional expansion of `zPainleveVHam`. -/
theorem zPainleveVHam_def (kInfSq kZeroSq γ δ τ z p_z : ℝ) :
    zPainleveVHam kInfSq kZeroSq γ δ τ z p_z =
      (1 / 2 : ℝ) * ((1 - z ^ 2) * p_z ^ 2 - 2 * kZeroSq / (1 + z) - 2 * kInfSq / (1 - z)) -
        (1 / 2 : ℝ) * γ * Real.exp τ * z - (1 / 4 : ℝ) * δ * Real.exp (2 * τ) * z ^ 2 := rfl

/-- Identification of `zPainleveVHam` with `lagrangeTopRoundZHam` at $I_1 = 1$. -/
theorem zPainleveVHam_eq_lagrangeTopRoundZHam (pPlus pMinus γ δ τ z p_z : ℝ) :
    zPainleveVHam (-pMinus ^ 2) (-pPlus ^ 2) γ δ τ z p_z =
      lagrangeTopRoundZHam 1
        (harmonicPotential (-(1 / 2 : ℝ) * γ * Real.exp τ) (-(1 / 4 : ℝ) * δ * Real.exp (2 * τ)))
        z p_z pPlus pMinus := by
  simp only [zPainleveVHam_def, lagrangeTopRoundZHam_apply, harmonicPotential_apply]; ring

private lemma hasDerivAt_zPainleveVHam_z (kInfSq kZeroSq γ δ τ p_z : ℝ) {z : ℝ}
    (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun ζ ↦ zPainleveVHam kInfSq kZeroSq γ δ τ ζ p_z)
      (-z * p_z ^ 2 + kZeroSq / (1 + z) ^ 2 - kInfSq / (1 - z) ^ 2 -
        (1 / 2 : ℝ) * γ * Real.exp τ - (1 / 2 : ℝ) * δ * Real.exp (2 * τ) * z) z := by
  have h1p : 1 + z ≠ 0 := by linarith [hz.1]
  have h1m : 1 - z ≠ 0 := by linarith [hz.2]
  have h_kin : HasDerivAt (fun ζ : ℝ ↦ (1 - ζ ^ 2) * p_z ^ 2) (-2 * z * p_z ^ 2) z := by
    have h1 : HasDerivAt (fun ζ : ℝ ↦ 1 - ζ ^ 2) (-2 * z) z :=
      ((hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_pow 2 z)).congr_deriv (by ring)
    exact (h1.mul_const (p_z ^ 2)).congr_deriv (by ring)
  have h_p : HasDerivAt (fun ζ : ℝ ↦ 2 * kZeroSq / (1 + ζ)) (-2 * kZeroSq / (1 + z) ^ 2) z := by
    have h1 : HasDerivAt (fun ζ : ℝ ↦ 1 + ζ) 1 z :=
      ((hasDerivAt_const z (1 : ℝ)).fun_add (hasDerivAt_id z)).congr_deriv (by ring)
    exact ((hasDerivAt_const z (2 * kZeroSq)).fun_div h1 h1p).congr_deriv (by ring)
  have h_m : HasDerivAt (fun ζ : ℝ ↦ 2 * kInfSq / (1 - ζ)) (2 * kInfSq / (1 - z) ^ 2) z := by
    have h1 : HasDerivAt (fun ζ : ℝ ↦ 1 - ζ) (-1) z :=
      ((hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id z)).congr_deriv (by ring)
    exact ((hasDerivAt_const z (2 * kInfSq)).fun_div h1 h1m).congr_deriv (by ring)
  have h_pot : HasDerivAt (fun ζ : ℝ ↦ (1 / 2 : ℝ) * γ * Real.exp τ * ζ +
      (1 / 4 : ℝ) * δ * Real.exp (2 * τ) * ζ ^ 2)
      ((1 / 2 : ℝ) * γ * Real.exp τ + (1 / 2 : ℝ) * δ * Real.exp (2 * τ) * z) z := by
    have hd1 : HasDerivAt (fun ζ : ℝ ↦ (1 / 2 : ℝ) * γ * Real.exp τ * ζ)
        ((1 / 2 : ℝ) * γ * Real.exp τ) z :=
      ((hasDerivAt_id z).const_mul ((1 / 2 : ℝ) * γ * Real.exp τ)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun ζ : ℝ ↦ (1 / 4 : ℝ) * δ * Real.exp (2 * τ) * ζ ^ 2)
        ((1 / 2 : ℝ) * δ * Real.exp (2 * τ) * z) z :=
      ((hasDerivAt_pow 2 z).const_mul ((1 / 4 : ℝ) * δ * Real.exp (2 * τ))).congr_deriv (by ring)
    exact hd1.fun_add hd2
  have hfull := (((h_kin.fun_sub h_p).fun_sub h_m).const_mul (1 / 2 : ℝ)).fun_sub h_pot
  refine (hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ζ ↦ by
    rw [zPainleveVHam_def]; ring)).congr_deriv (by ring)

/-- **Hamiltonian system equivalence for algebraic $P_V$:** $z' = (1 - z^2) p_z$ and
$p_z' = -\partial H / \partial z$. -/
theorem isZPainleveVOn_iff_zHamiltonian {kInfSq kZeroSq γ δ : ℝ} {z : ℝ → ℝ} {s : Set ℝ} :
    IsZPainleveVOn kInfSq kZeroSq γ δ z s ↔
      IsOpen s ∧ (∀ τ ∈ s, z τ ∈ Set.Ioo (-1 : ℝ) 1) ∧ ∃ p_z : ℝ → ℝ, ∀ τ ∈ s,
        HasDerivAt z ((1 - z τ ^ 2) * p_z τ) τ ∧
          HasDerivAt p_z (-deriv (fun ζ ↦ zPainleveVHam kInfSq kZeroSq γ δ τ ζ (p_z τ)) (z τ))
            τ := by
  rw [isZPainleveVOn_iff_deriv_deriv_eq]; constructor
  · rintro ⟨hs, hz_cd, hz_Ioo, hode⟩
    refine ⟨hs, hz_Ioo, fun τ ↦ deriv z τ / (1 - z τ ^ 2), fun τ hτ ↦ ?_⟩
    obtain ⟨hzd, hzdd⟩ := contDiffOn2_derivs hs hz_cd
    have hne : 1 - z τ ^ 2 ≠ 0 := by have h := hz_Ioo τ hτ; nlinarith [h.1, h.2]
    have hden : HasDerivAt (fun t ↦ 1 - z t ^ 2) (-2 * z τ * deriv z τ) τ :=
      ((hasDerivAt_const τ (1 : ℝ)).fun_sub ((hzd τ hτ).hasDerivAt.fun_pow 2)).congr_deriv
        (by ring)
    refine ⟨by simpa [mul_div_cancel₀ _ hne] using (hzd τ hτ).hasDerivAt, ?_⟩
    rw [(hasDerivAt_zPainleveVHam_z kInfSq kZeroSq γ δ τ (deriv z τ / (1 - z τ ^ 2))
      (hz_Ioo τ hτ)).deriv]
    refine ((hzdd τ hτ).hasDerivAt.div hden hne).congr_deriv ?_
    rw [hode τ hτ, zPainleveVRHS_def]
    have h1p : 1 + z τ ≠ 0 := by linarith [(hz_Ioo τ hτ).1]
    have h1m : 1 - z τ ≠ 0 := by linarith [(hz_Ioo τ hτ).2]
    field_simp [hne, h1p, h1m]; ring
  · rintro ⟨hs, hz_Ioo, p_z, hp⟩
    have hz_diff : ∀ t ∈ s, DifferentiableAt ℝ z t := fun t ht ↦ (hp t ht).1.differentiableAt
    have hp_diff : ∀ t ∈ s, DifferentiableAt ℝ p_z t := fun t ht ↦ (hp t ht).2.differentiableAt
    have hz_cont : ContinuousOn z s := fun t ht ↦ (hz_diff t ht).continuousAt.continuousWithinAt
    have hp_cont : ContinuousOn p_z s := fun t ht ↦ (hp t ht).2.continuousAt.continuousWithinAt
    have hdz_eq : ∀ t ∈ s, deriv z t = (1 - z t ^ 2) * p_z t := fun t ht ↦ (hp t ht).1.deriv
    have hdp_eq : ∀ t ∈ s, deriv p_z t = z t * p_z t ^ 2 + (-kZeroSq) / (1 + z t) ^ 2 +
        kInfSq / (1 - z t) ^ 2 + (1 / 2 : ℝ) * γ * Real.exp t +
        (1 / 2 : ℝ) * δ * Real.exp (2 * t) * z t := fun t ht ↦ by
      rw [(hp t ht).2.deriv,
        (hasDerivAt_zPainleveVHam_z kInfSq kZeroSq γ δ t (p_z t) (hz_Ioo t ht)).deriv]; ring
    have hp_cd1 : ContDiffOn ℝ 1 p_z s := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
      refine ⟨fun t ht ↦ (hp_diff t ht).differentiableWithinAt, fun h ↦ absurd h (by decide), ?_⟩
      rw [contDiffOn_zero]
      have h1p : ∀ t ∈ s, (1 + z t) ^ 2 ≠ 0 :=
        fun t ht ↦ pow_ne_zero 2 (by linarith [(hz_Ioo t ht).1])
      have h1m : ∀ t ∈ s, (1 - z t) ^ 2 ≠ 0 :=
        fun t ht ↦ pow_ne_zero 2 (by linarith [(hz_Ioo t ht).2])
      have hexp2 : ContinuousOn (fun t : ℝ ↦ Real.exp (2 * t)) s :=
        Real.continuousOn_exp.comp (continuousOn_const.fun_mul continuousOn_id) (mapsTo_univ _ _)
      exact (((((hz_cont.fun_mul (hp_cont.fun_pow 2)).fun_add
          ((continuousOn_const (c := (-kZeroSq))).div₀
            ((continuousOn_const (c := (1 : ℝ))).fun_add hz_cont |>.fun_pow 2) h1p)).fun_add
          ((continuousOn_const (c := kInfSq)).div₀
            ((continuousOn_const (c := (1 : ℝ))).fun_sub hz_cont |>.fun_pow 2) h1m)).fun_add
          ((continuousOn_const (c := (1 / 2 : ℝ) * γ)).fun_mul Real.continuousOn_exp)).fun_add
          (((continuousOn_const (c := (1 / 2 : ℝ) * δ)).fun_mul hexp2).fun_mul hz_cont)).congr
        hdp_eq
    have hz_cd1 : ContDiffOn ℝ 1 z s := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
      refine ⟨fun t ht ↦ (hz_diff t ht).differentiableWithinAt, fun h ↦ absurd h (by decide), ?_⟩
      rw [contDiffOn_zero]
      exact (((continuousOn_const (c := (1 : ℝ))).fun_sub (hz_cont.fun_pow 2)).fun_mul
        hp_cont).congr hdz_eq
    have hz_cd2 : ContDiffOn ℝ 2 z s := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
      refine ⟨fun t ht ↦ (hz_diff t ht).differentiableWithinAt, fun h ↦ absurd h (by decide), ?_⟩
      exact (((contDiffOn_const (c := (1 : ℝ))).sub (hz_cd1.pow 2)).mul hp_cd1).congr hdz_eq
    refine ⟨hs, hz_cd2, hz_Ioo, fun τ hτ ↦ ?_⟩
    have hne : 1 - z τ ^ 2 ≠ 0 := by have h := hz_Ioo τ hτ; nlinarith [h.1, h.2]
    have h1p : 1 + z τ ≠ 0 := by linarith [(hz_Ioo τ hτ).1]
    have h1m : 1 - z τ ≠ 0 := by linarith [(hz_Ioo τ hτ).2]
    have hdz_nhds : deriv z =ᶠ[𝓝 τ] fun t ↦ (1 - z t ^ 2) * p_z t :=
      eventuallyEq_of_mem (hs.mem_nhds hτ) hdz_eq
    have h1 : HasDerivAt (fun t ↦ 1 - z t ^ 2) (-2 * z τ * deriv z τ) τ :=
      ((hasDerivAt_const τ (1 : ℝ)).fun_sub ((hz_diff τ hτ).hasDerivAt.fun_pow 2)).congr_deriv
        (by ring)
    rw [hdz_nhds.deriv_eq, (h1.fun_mul (hp_diff τ hτ).hasDerivAt).deriv, hdz_eq τ hτ,
      hdp_eq τ hτ, zPainleveVRHS_def]
    field_simp [hne, h1p, h1m]; ring

private lemma cos_comp_ode_rel {kInfSq kZeroSq γ δ : ℝ} {y : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hy_cd : ContDiffOn ℝ 2 y s) (hs2 : ∀ τ ∈ s, Real.sin (y τ / 2) ≠ 0)
    (hc2 : ∀ τ ∈ s, Real.cos (y τ / 2) ≠ 0) {τ : ℝ} (hτ : τ ∈ s) :
    deriv (deriv (fun t ↦ Real.cos (y t))) τ -
        zPainleveVRHS kInfSq kZeroSq γ δ τ (Real.cos (y τ))
          (deriv (fun t ↦ Real.cos (y t)) τ) =
      -Real.sin (y τ) * (deriv (deriv y) τ + V_trig_deriv kInfSq kZeroSq γ δ τ (y τ)) := by
  obtain ⟨hy_diff, hyd_diff⟩ := contDiffOn2_derivs hs hy_cd
  have hd1 : ∀ t ∈ s, HasDerivAt (fun x ↦ Real.cos (y x)) (-Real.sin (y t) * deriv y t) t :=
    fun t ht ↦ ((Real.hasDerivAt_cos (y t)).comp t (hy_diff t ht).hasDerivAt).congr_deriv
      (by ring)
  have hd1_nhds : deriv (fun x ↦ Real.cos (y x)) =ᶠ[𝓝 τ] fun t ↦ -Real.sin (y t) * deriv y t :=
    eventuallyEq_of_mem (hs.mem_nhds hτ) fun t ht ↦ (hd1 t ht).deriv
  have h_sin_d : HasDerivAt (fun t ↦ -Real.sin (y t)) (-Real.cos (y τ) * deriv y τ) τ :=
    (((Real.hasDerivAt_sin (y τ)).comp τ (hy_diff τ hτ).hasDerivAt).fun_neg).congr_deriv (by ring)
  rw [((h_sin_d.fun_mul (hyd_diff τ hτ).hasDerivAt).congr_of_eventuallyEq hd1_nhds).deriv,
    (hd1 τ hτ).deriv, V_trig_deriv_def, zPainleveVRHS_def]
  have hsin_eq : Real.sin (y τ) = 2 * Real.sin (y τ / 2) * Real.cos (y τ / 2) := by
    simpa [two_mul] using Real.sin_two_mul (y τ / 2)
  have hcos_eq : Real.cos (y τ) = Real.cos (y τ / 2) ^ 2 - Real.sin (y τ / 2) ^ 2 := by
    simpa [two_mul] using Real.cos_two_mul' (y τ / 2)
  have hsq := Real.sin_sq_add_cos_sq (y τ / 2)
  have h1p : 1 + Real.cos (y τ) = 2 * Real.cos (y τ / 2) ^ 2 := by linarith
  have h1m : 1 - Real.cos (y τ) = 2 * Real.sin (y τ / 2) ^ 2 := by linarith
  have hS : 2 * Real.sin (y τ / 2) * Real.cos (y τ / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (hs2 τ hτ)) (hc2 τ hτ)
  rw [h1p, h1m, show 1 - Real.cos (y τ) ^ 2 = Real.sin (y τ) ^ 2 by
    linarith [Real.sin_sq_add_cos_sq (y τ)], hsin_eq]
  field_simp [hs2 τ hτ, hc2 τ hτ, hS]; ring

/-- **Cosine transformation equivalence (`eqn:PVz` ↔ `eqn:trigform`):** for `y` in $(0, \pi)$
on `s`, `fun τ ↦ Real.cos (y τ)` solves `IsZPainleveVOn` iff `y` solves `IsTrigPainleveVOn`. -/
theorem isZPainleveVOn_cos_iff_isTrigPainleveVOn {kInfSq kZeroSq γ δ : ℝ} {y : ℝ → ℝ}
    {s : Set ℝ} (hy_mem : ∀ τ ∈ s, y τ ∈ Set.Ioo 0 Real.pi) :
    IsZPainleveVOn kInfSq kZeroSq γ δ (fun τ ↦ Real.cos (y τ)) s ↔
      IsTrigPainleveVOn kInfSq kZeroSq γ δ y s := by
  rw [isZPainleveVOn_iff_deriv_deriv_eq]
  have hcd_iff : ContDiffOn ℝ 2 (fun τ ↦ Real.cos (y τ)) s ↔ ContDiffOn ℝ 2 y s :=
    ⟨fun hcz ↦ (Real.contDiffOn_arccos.comp hcz fun τ hτ ↦ by
      have hI := cos_mem_Ioo (hy_mem τ hτ).1 (hy_mem τ hτ).2
      rintro (h | h) <;> rw [h] at hI <;> linarith [hI.1, hI.2]).congr fun τ hτ ↦
        (Real.arccos_cos (hy_mem τ hτ).1.le (hy_mem τ hτ).2.le).symm,
      fun hy ↦ Real.contDiff_cos.contDiffOn.comp hy (fun _ _ ↦ mem_univ _)⟩
  have hIoo : ∀ τ ∈ s, Real.cos (y τ) ∈ Set.Ioo (-1 : ℝ) 1 := fun τ hτ ↦
    cos_mem_Ioo (hy_mem τ hτ).1 (hy_mem τ hτ).2
  have htrig_nz : ∀ τ ∈ s, Real.sin (y τ / 2) ≠ 0 ∧ Real.cos (y τ / 2) ≠ 0 := fun τ hτ ↦
    sin_half_cos_half_ne_zero (Real.sin_pos_of_pos_of_lt_pi (hy_mem τ hτ).1 (hy_mem τ hτ).2).ne'
  constructor
  · rintro ⟨hs, hcz, _, hode⟩
    have hy_cd := hcd_iff.mp hcz
    refine ⟨hs, hy_cd, htrig_nz, fun τ hτ ↦ ?_⟩
    have hr := cos_comp_ode_rel (kInfSq := kInfSq) (kZeroSq := kZeroSq) (γ := γ) (δ := δ)
      hs hy_cd (fun t ht ↦ (htrig_nz t ht).1) (fun t ht ↦ (htrig_nz t ht).2) hτ
    rw [hode τ hτ, sub_self] at hr
    have hsin0 : -Real.sin (y τ) ≠ 0 :=
      neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (hy_mem τ hτ).1 (hy_mem τ hτ).2).ne'
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hr.symm).resolve_left hsin0)
  · intro hy
    refine ⟨hy.isOpen, hcd_iff.mpr hy.contDiffOn, hIoo, fun τ hτ ↦ ?_⟩
    have hr := cos_comp_ode_rel (kInfSq := kInfSq) (kZeroSq := kZeroSq) (γ := γ) (δ := δ)
      hy.isOpen hy.contDiffOn (fun t ht ↦ hy.sin_half_ne_zero ht)
      (fun t ht ↦ hy.cos_half_ne_zero ht) hτ
    rw [hy.deriv_deriv_eq hτ, neg_add_cancel, mul_zero] at hr; exact sub_eq_zero.mp hr

/-- Forward implication from trigonometric $P_V$ to algebraic $z$-$P_V$ via $z = \cos y$. -/
theorem IsTrigPainleveVOn.isZPainleveVOn_cos {kInfSq kZeroSq γ δ : ℝ} {y : ℝ → ℝ} {s : Set ℝ}
    (hy : IsTrigPainleveVOn kInfSq kZeroSq γ δ y s) :
    IsZPainleveVOn kInfSq kZeroSq γ δ (fun τ ↦ Real.cos (y τ)) s := by
  rw [isZPainleveVOn_iff_deriv_deriv_eq]
  refine ⟨hy.isOpen, Real.contDiff_cos.contDiffOn.comp hy.contDiffOn (fun _ _ ↦ mem_univ _),
    fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hsin_nz : Real.sin (y τ) ≠ 0 := by
      have h := Real.sin_two_mul (y τ / 2); rw [show 2 * (y τ / 2) = y τ by ring] at h; rw [h]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (hy.sin_half_ne_zero hτ))
        (hy.cos_half_ne_zero hτ)
    have hs := sq_pos_of_ne_zero hsin_nz
    have hsq : Real.cos (y τ) ^ 2 < 1 := by linarith [Real.sin_sq_add_cos_sq (y τ)]
    exact abs_lt.mp ((sq_lt_one_iff_abs_lt_one (Real.cos (y τ))).mp hsq)
  · have hr := cos_comp_ode_rel (kInfSq := kInfSq) (kZeroSq := kZeroSq) (γ := γ) (δ := δ)
      hy.isOpen hy.contDiffOn (fun t ht ↦ hy.sin_half_ne_zero ht)
      (fun t ht ↦ hy.cos_half_ne_zero ht) hτ
    rw [hy.deriv_deriv_eq hτ, neg_add_cancel, mul_zero] at hr; exact sub_eq_zero.mp hr

private lemma mobiusZToW_ode_rel {kInfSq kZeroSq γ δ : ℝ} {z : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hz_cd : ContDiffOn ℝ 2 z s) (hz_Ioo : ∀ τ ∈ s, z τ ∈ Set.Ioo (-1 : ℝ) 1)
    {τ : ℝ} (hτ : τ ∈ s) :
    deriv (deriv (fun t ↦ mobiusZToW (z t))) τ -
        modifiedPainleveVRHS kInfSq kZeroSq γ δ τ (mobiusZToW (z τ))
          (deriv (fun t ↦ mobiusZToW (z t)) τ) =
      -(2 / (1 - z τ) ^ 2) *
        (deriv (deriv z) τ - zPainleveVRHS kInfSq kZeroSq γ δ τ (z τ) (deriv z τ)) := by
  obtain ⟨hz_diff, hzd_diff⟩ := contDiffOn2_derivs hs hz_cd
  have hm_d : ∀ {x : ℝ}, x ≠ 1 → HasDerivAt mobiusZToW (-2 / (1 - x) ^ 2) x := fun {x} hx ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -(1 + u)) (-1) x :=
      (((hasDerivAt_id x).const_add 1).fun_neg).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).congr_deriv (by ring)
    refine (h1.fun_div h2 (sub_ne_zero.mpr hx.symm)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by rw [mobiusZToW_apply]) |>.congr_deriv ?_
    field_simp [sub_ne_zero.mpr hx.symm]; ring
  have hd1 : ∀ t ∈ s, HasDerivAt (fun x ↦ mobiusZToW (z x)) (-2 / (1 - z t) ^ 2 * deriv z t) t :=
    fun t ht ↦ (hm_d (hz_Ioo t ht).2.ne).comp t (hz_diff t ht).hasDerivAt
  have hd1_nhds : deriv (fun x ↦ mobiusZToW (z x)) =ᶠ[𝓝 τ]
      fun t ↦ -2 / (1 - z t) ^ 2 * deriv z t :=
    eventuallyEq_of_mem (hs.mem_nhds hτ) fun t ht ↦ (hd1 t ht).deriv
  have h1p : 1 + z τ ≠ 0 := by linarith [(hz_Ioo τ hτ).1]
  have h1m : 1 - z τ ≠ 0 := by linarith [(hz_Ioo τ hτ).2]
  have hcoeff : HasDerivAt (fun t ↦ -2 / (1 - z t) ^ 2) (-4 / (1 - z τ) ^ 3 * deriv z τ) τ := by
    have h1m_d : HasDerivAt (fun t ↦ 1 - z t) (-deriv z τ) τ :=
      ((hasDerivAt_const τ (1 : ℝ)).fun_sub (hz_diff τ hτ).hasDerivAt).congr_deriv (by ring)
    have hden : HasDerivAt (fun t ↦ (1 - z t) ^ 2) (-2 * (1 - z τ) * deriv z τ) τ :=
      (h1m_d.fun_pow 2).congr_deriv (by ring)
    exact ((hasDerivAt_const τ (-2 : ℝ)).fun_div hden (pow_ne_zero 2 h1m)).congr_deriv (by
      field_simp [h1m]; ring)
  rw [((hcoeff.fun_mul (hzd_diff τ hτ).hasDerivAt).congr_of_eventuallyEq hd1_nhds).deriv,
    (hd1 τ hτ).deriv, mobiusZToW_apply, modifiedPainleveVRHS_def, zPainleveVRHS_def]
  have h1sq : 1 - z τ ^ 2 ≠ 0 := by have h := hz_Ioo τ hτ; nlinarith [h.1, h.2]
  have hw0 : -(1 + z τ) / (1 - z τ) ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1p) h1m
  have hw1 : -(1 + z τ) / (1 - z τ) - 1 ≠ 0 := by
    rw [div_sub_one h1m]; exact div_ne_zero (by linarith) h1m
  field_simp [h1p, h1m, h1sq, hw0, hw1]; ring

/-- **Möbius equivalence (`IsModifiedPainleveVOn` ↔ `IsZPainleveVOn`):** $w = -(1+z)/(1-z)$. -/
theorem isModifiedPainleveVOn_mobius_iff_isZPainleveVOn {kInfSq kZeroSq γ δ : ℝ} {z : ℝ → ℝ}
    {s : Set ℝ} (hz_Ioo : ∀ τ ∈ s, z τ ∈ Set.Ioo (-1 : ℝ) 1) :
    IsModifiedPainleveVOn kInfSq kZeroSq γ δ (fun τ ↦ mobiusZToW (z τ)) s ↔
      IsZPainleveVOn kInfSq kZeroSq γ δ z s := by
  rw [isZPainleveVOn_iff_deriv_deriv_eq]
  have hm_cd : ContDiffOn ℝ 2 mobiusZToW {1}ᶜ := by
    change ContDiffOn ℝ 2 (fun x : ℝ ↦ -(1 + x) / (1 - x)) {1}ᶜ
    exact (contDiff_const.add contDiff_id).neg.contDiffOn.fun_div
      (contDiff_const.sub contDiff_id).contDiffOn fun _ hx ↦ sub_ne_zero.mpr (Ne.symm hx)
  have hmw_cd : ContDiffOn ℝ 2 mobiusWToZ {1}ᶜ := by
    change ContDiffOn ℝ 2 (fun w : ℝ ↦ (w + 1) / (w - 1)) {1}ᶜ
    exact (contDiff_id.add contDiff_const).contDiffOn.fun_div
      (contDiff_id.sub contDiff_const).contDiffOn fun _ hx ↦ sub_ne_zero.mpr hx
  constructor
  · intro hw
    have hz_cd : ContDiffOn ℝ 2 z s := (hmw_cd.comp hw.contDiffOn fun τ hτ ↦
      ((mapsTo_mobiusZToW_Ioo (hz_Ioo τ hτ)).trans zero_lt_one).ne).congr fun τ hτ ↦
        (mobiusWToZ_mobiusZToW (hz_Ioo τ hτ).2.ne).symm
    refine ⟨hw.isOpen, hz_cd, hz_Ioo, fun τ hτ ↦ ?_⟩
    have hrel := mobiusZToW_ode_rel (kInfSq := kInfSq) (kZeroSq := kZeroSq) (γ := γ) (δ := δ)
      hw.isOpen hz_cd hz_Ioo hτ
    rw [hw.deriv_deriv_eq hτ, sub_self] at hrel
    have h1m : 1 - z τ ≠ 0 := by linarith [(hz_Ioo τ hτ).2]
    have hfac : -(2 / (1 - z τ) ^ 2) ≠ 0 := neg_ne_zero.mpr (by positivity)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hrel.symm).resolve_left hfac)
  · rintro ⟨hs, hz_cd, _, hode⟩
    refine ⟨hs, hm_cd.comp hz_cd fun τ hτ ↦ (hz_Ioo τ hτ).2.ne, fun τ hτ ↦
      ⟨(mapsTo_mobiusZToW_Ioo (hz_Ioo τ hτ)).ne,
        ((mapsTo_mobiusZToW_Ioo (hz_Ioo τ hτ)).trans zero_lt_one).ne⟩, fun τ hτ ↦ ?_⟩
    have hrel := mobiusZToW_ode_rel (kInfSq := kInfSq) (kZeroSq := kZeroSq) (γ := γ) (δ := δ)
      hs hz_cd hz_Ioo hτ
    rw [hode τ hτ, sub_self, mul_zero] at hrel; exact sub_eq_zero.mp hrel

/-- **Inverse Möbius equivalence (`IsZPainleveVOn` ↔ `IsModifiedPainleveVOn`):** $w < 0$. -/
theorem isZPainleveVOn_mobiusWToZ_iff_isModifiedPainleveVOn {kInfSq kZeroSq γ δ : ℝ}
    {w : ℝ → ℝ} {s : Set ℝ} (hw_neg : ∀ τ ∈ s, w τ < 0) :
    IsZPainleveVOn kInfSq kZeroSq γ δ (fun τ ↦ mobiusWToZ (w τ)) s ↔
      IsModifiedPainleveVOn kInfSq kZeroSq γ δ w s := by
  rw [← isModifiedPainleveVOn_mobius_iff_isZPainleveVOn
    (fun τ hτ ↦ mapsTo_mobiusWToZ_Iio (hw_neg τ hτ))]
  exact ⟨fun h ↦ h.congr fun τ hτ ↦ mobiusZToW_mobiusWToZ ((hw_neg τ hτ).trans zero_lt_one).ne,
    fun h ↦ h.congr fun τ hτ ↦ (mobiusZToW_mobiusWToZ ((hw_neg τ hτ).trans zero_lt_one).ne).symm⟩

/-- Forward implication from `IsZPainleveVOn` to `IsModifiedPainleveVOn` under $w = -(1+z)/(1-z)$.
-/
theorem IsZPainleveVOn.isModifiedPainleveVOn_mobiusZToW {kInfSq kZeroSq γ δ : ℝ} {z : ℝ → ℝ}
    {s : Set ℝ} (hz : IsZPainleveVOn kInfSq kZeroSq γ δ z s) :
    IsModifiedPainleveVOn kInfSq kZeroSq γ δ (fun τ ↦ mobiusZToW (z τ)) s :=
  (isModifiedPainleveVOn_mobius_iff_isZPainleveVOn hz.2.2.1).mpr hz

/-- Printed right-hand side of `eqn:PVz` in the source paper (before clearing $1 - z^2$). -/
noncomputable def printedZPainleveVDivRHS (pPlus pMinus γ δ τ z z' : ℝ) : ℝ :=
  (-z / (1 - z ^ 2) ^ 2) * z' ^ 2 + pPlus ^ 2 / (1 + z) ^ 2 - pMinus ^ 2 / (1 - z) ^ 2 -
    γ * Real.exp τ - (1 / 2 : ℝ) * δ * Real.exp (2 * τ) * z

/-- Exact discrepancy between true `eqn:PVz` and printed `printedZPainleveVDivRHS`. -/
theorem printed_PVz_rhs_sub_exact (pPlus pMinus γ δ τ z z' : ℝ) :
    ((-z / (1 - z ^ 2) ^ 2) * z' ^ 2 + (-(-pPlus ^ 2)) / (1 + z) ^ 2 +
        (-pMinus ^ 2) / (1 - z) ^ 2 + (1 / 2 : ℝ) * γ * Real.exp τ +
        (1 / 2 : ℝ) * δ * Real.exp (2 * τ) * z) -
      printedZPainleveVDivRHS pPlus pMinus γ δ τ z z' =
      (3 / 2 : ℝ) * γ * Real.exp τ + δ * Real.exp (2 * τ) * z := by
  simp only [printedZPainleveVDivRHS]; ring

/-- Non-constant solution $z(\tau) = \tanh(e^\tau)$ of `IsZPainleveVOn 0 0 2 (-2)` on `ℝ`. -/
theorem zPainleveV_tanh_exp_witness :
    IsZPainleveVOn 0 0 2 (-2) (fun τ ↦ Real.tanh (Real.exp τ)) Set.univ := by
  rw [isZPainleveVOn_iff_deriv_deriv_eq]
  have htanh_mem : ∀ x : ℝ, Real.tanh x ∈ Set.Ioo (-1 : ℝ) 1 := fun x ↦ by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hc := Real.cosh_pos x
    have hsq : Real.sinh x ^ 2 < Real.cosh x ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq x]
    have habs : |Real.sinh x| < Real.cosh x := by
      have := sq_lt_sq.mp hsq; rwa [abs_of_pos hc] at this
    exact abs_lt.mp (by rw [abs_div, abs_of_pos hc, div_lt_one hc]; exact habs)
  have htanh_cd : ContDiff ℝ 2 Real.tanh := by
    rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'
  have htanh_d : ∀ x : ℝ, HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := fun x ↦ by
    refine ((Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x)
      (Real.cosh_pos x).ne').congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
        rw [Real.tanh_eq_sinh_div_cosh]) |>.congr_deriv ?_
    have hid := Real.cosh_sq_sub_sinh_sq x
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos x).ne']
  refine ⟨isOpen_univ, (htanh_cd.comp Real.contDiff_exp).contDiffOn,
    fun τ _ ↦ htanh_mem (Real.exp τ), fun τ _ ↦ ?_⟩
  have hd1 : ∀ t : ℝ, HasDerivAt (fun x ↦ Real.tanh (Real.exp x))
      (Real.exp t * (1 - Real.tanh (Real.exp t) ^ 2)) t := fun t ↦
    ((htanh_d (Real.exp t)).comp t (Real.hasDerivAt_exp t)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t ↦ Real.exp t * (1 - Real.tanh (Real.exp t) ^ 2))
      (Real.exp τ * (1 - Real.tanh (Real.exp τ) ^ 2) -
        2 * Real.exp τ ^ 2 * Real.tanh (Real.exp τ) * (1 - Real.tanh (Real.exp τ) ^ 2)) τ :=
    ((Real.hasDerivAt_exp τ).fun_mul
      ((hasDerivAt_const τ (1 : ℝ)).fun_sub ((hd1 τ).fun_pow 2))).congr_deriv (by ring)
  have hdeq : deriv (fun x ↦ Real.tanh (Real.exp x)) =
      fun t ↦ Real.exp t * (1 - Real.tanh (Real.exp t) ^ 2) := funext fun t ↦ (hd1 t).deriv
  rw [hdeq, hd2.deriv, zPainleveVRHS_def,
    show Real.exp (2 * τ) = Real.exp τ ^ 2 by rw [two_mul, Real.exp_add, sq]]
  dsimp only
  have hne : 1 - Real.tanh (Real.exp τ) ^ 2 ≠ 0 := by
    have h := htanh_mem (Real.exp τ); nlinarith [h.1, h.2]
  field_simp [hne]; ring

/-- Counterexample showing `z(τ) = cos(arccos(tanh(exp τ)))` solves `IsZPainleveVOn`, whereas the
printed `eqn:PVz` fails at $\tau = 0$. -/
theorem printed_PVz_fails_on_trig_sol :
    let y : ℝ → ℝ := fun τ ↦ Real.arccos (Real.tanh (Real.exp τ))
    let z : ℝ → ℝ := fun τ ↦ Real.cos (y τ)
    IsTrigPainleveVOn 0 0 2 (-2) y Set.univ ∧ IsZPainleveVOn 0 0 2 (-2) z Set.univ ∧
      (1 / (1 - z 0 ^ 2)) * deriv (deriv z) 0 ≠
        printedZPainleveVDivRHS 0 0 2 (-2) 0 (z 0) (deriv z 0) := by
  intro y z
  have hz_ex := zPainleveV_tanh_exp_witness
  have hy_mem : ∀ τ ∈ (Set.univ : Set ℝ), y τ ∈ Set.Ioo 0 Real.pi := fun τ _ ↦
    ⟨Real.arccos_pos.mpr (hz_ex.mem_Ioo (mem_univ τ)).2,
      Real.arccos_lt_pi.mpr (hz_ex.mem_Ioo (mem_univ τ)).1⟩
  have hz_eq : z = fun τ ↦ Real.tanh (Real.exp τ) := funext fun τ ↦
    Real.cos_arccos (hz_ex.mem_Ioo (mem_univ τ)).1.le (hz_ex.mem_Ioo (mem_univ τ)).2.le
  have hz : IsZPainleveVOn 0 0 2 (-2) z Set.univ := hz_eq ▸ hz_ex
  refine ⟨(isZPainleveVOn_cos_iff_isTrigPainleveVOn hy_mem).mp hz, hz, ?_⟩
  have hode := hz.2.2.2 0 (mem_univ 0)
  have hdiff := printed_PVz_rhs_sub_exact 0 0 2 (-2) 0 (z 0) (deriv z 0)
  simp only [neg_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one] at hdiff hode
  have hz_lt : z 0 < 1 := (hz.mem_Ioo (mem_univ 0)).2
  intro heq; rw [← hode, heq, sub_self] at hdiff; linarith

end AlgebraicPainleveV

/-! ### 5. Time-Dependent Schrödinger Equation and Non-Degenerate Witnesses -/

section TimeDepSchrodinger

/-- Time-dependent confluent Heun Schrödinger PDE $i \hbar \partial_t \Psi = L_{CH}(t) \Psi$. -/
def IsTimeDepConfluentHeunSchrodingerOn (I₁ hbar γ δ pPlus pMinus : ℝ)
    (Ψ : ℝ → ℝ → ℂ) (sθ st : Set ℝ) : Prop :=
  I₁ ≠ 0 ∧ hbar ≠ 0 ∧ IsOpen sθ ∧ IsOpen st ∧ (∀ θ ∈ sθ, Real.sin θ ≠ 0) ∧
    (∀ t ∈ st, ContDiffOn ℝ 2 (fun θ ↦ Ψ θ t) sθ) ∧
    (∀ θ ∈ sθ, DifferentiableOn ℝ (fun t ↦ Ψ θ t) st) ∧
    ∀ θ ∈ sθ, ∀ t ∈ st, Complex.I * (hbar : ℂ) * deriv (fun τ ↦ Ψ θ τ) t =
      confluentHeunTrigOpC I₁ (-(γ * Real.exp (t / I₁)) / (2 * I₁))
        (-(δ * Real.exp (2 * t / I₁)) / (4 * I₁)) pPlus pMinus (fun ϑ ↦ Ψ ϑ t) θ

/-- Definitional expansion of `IsTimeDepConfluentHeunSchrodingerOn`. -/
theorem isTimeDepConfluentHeunSchrodingerOn_def (I₁ hbar γ δ pPlus pMinus : ℝ)
    (Ψ : ℝ → ℝ → ℂ) (sθ st : Set ℝ) :
    IsTimeDepConfluentHeunSchrodingerOn I₁ hbar γ δ pPlus pMinus Ψ sθ st = (I₁ ≠ 0 ∧ hbar ≠ 0 ∧
      IsOpen sθ ∧ IsOpen st ∧ (∀ θ ∈ sθ, Real.sin θ ≠ 0) ∧
      (∀ t ∈ st, ContDiffOn ℝ 2 (fun θ ↦ Ψ θ t) sθ) ∧
      (∀ θ ∈ sθ, DifferentiableOn ℝ (fun t ↦ Ψ θ t) st) ∧
      ∀ θ ∈ sθ, ∀ t ∈ st, Complex.I * (hbar : ℂ) * deriv (fun τ ↦ Ψ θ τ) t =
        confluentHeunTrigOpC I₁ (-(γ * Real.exp (t / I₁)) / (2 * I₁))
          (-(δ * Real.exp (2 * t / I₁)) / (4 * I₁)) pPlus pMinus (fun ϑ ↦ Ψ ϑ t) θ) := rfl

/-- Characterization of `IsTimeDepConfluentHeunSchrodingerOn`. -/
@[simp, grind =]
theorem isTimeDepConfluentHeunSchrodingerOn_iff {I₁ hbar γ δ pPlus pMinus : ℝ}
    {Ψ : ℝ → ℝ → ℂ} {sθ st : Set ℝ} :
    IsTimeDepConfluentHeunSchrodingerOn I₁ hbar γ δ pPlus pMinus Ψ sθ st ↔
      I₁ ≠ 0 ∧ hbar ≠ 0 ∧ IsOpen sθ ∧ IsOpen st ∧ (∀ θ ∈ sθ, Real.sin θ ≠ 0) ∧
      (∀ t ∈ st, ContDiffOn ℝ 2 (fun θ ↦ Ψ θ t) sθ) ∧
      (∀ θ ∈ sθ, DifferentiableOn ℝ (fun t ↦ Ψ θ t) st) ∧
      ∀ θ ∈ sθ, ∀ t ∈ st, Complex.I * (hbar : ℂ) * deriv (fun τ ↦ Ψ θ τ) t =
        confluentHeunTrigOpC I₁ (-(γ * Real.exp (t / I₁)) / (2 * I₁))
          (-(δ * Real.exp (2 * t / I₁)) / (4 * I₁)) pPlus pMinus (fun ϑ ↦ Ψ ϑ t) θ := Iff.rfl

/-- **Separation of variables ($\gamma = \delta = 0$):** $\exp(-i\lambda t / \hbar) \psi(\theta)$
solves `IsTimeDepConfluentHeunSchrodingerOn` when $\psi$ has eigenvalue $\lambda$. -/
theorem isTimeDepConfluentHeunSchrodingerOn_of_eigenfn {I₁ hbar pPlus pMinus lam : ℝ}
    (hI₁ : I₁ ≠ 0) (hhbar : hbar ≠ 0) {ψ : ℝ → ℝ} {sθ st : Set ℝ} (hst : IsOpen st)
    (hψ : IsConfluentHeunTrigEigenfn I₁ 0 0 pPlus pMinus lam ψ sθ) :
    IsTimeDepConfluentHeunSchrodingerOn I₁ hbar 0 0 pPlus pMinus
      (fun θ t ↦ Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ) / (hbar : ℂ)) * (ψ θ : ℂ))
      sθ st := by
  have hlin : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ -Complex.I * (lam : ℂ) * (τ : ℂ) / (hbar : ℂ))
      (-Complex.I * (lam : ℂ) / (hbar : ℂ)) t := fun t ↦
    ((((hasDerivAt_id t).ofReal_comp.const_mul (-Complex.I * (lam : ℂ))).div_const
      (hbar : ℂ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
        simp [mul_assoc])).congr_deriv (by simp)
  refine ⟨hI₁, hhbar, hψ.1, hst, hψ.2.2.1, fun t _ ↦
    contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hψ.2.1),
    fun θ _ t _ ↦ ((hlin t).cexp.mul_const (ψ θ : ℂ)).differentiableAt.differentiableWithinAt,
    fun θ hθ t _ ↦ ?_⟩
  rw [((hlin t).cexp.mul_const (ψ θ : ℂ)).deriv,
    show -(0 * Real.exp (t / I₁)) / (2 * I₁) = 0 by ring,
    show -(0 * Real.exp (2 * t / I₁)) / (4 * I₁) = 0 by ring,
    confluentHeunTrigOpC_const_mul_ofReal I₁ 0 0 pPlus pMinus _ (hψ.2.2.1 θ hθ)
      (hψ.2.1.contDiffAt (hψ.1.mem_nhds hθ)), hψ.2.2.2 θ hθ]
  have hbarC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
  push_cast; field_simp [hbarC]
  rw [show Complex.I ^ 2 * (lam : ℂ) * (ψ θ : ℂ) = (Complex.I ^ 2) * ((lam : ℂ) * (ψ θ : ℂ)) by
    ring, Complex.I_sq]; ring

/-- **Non-degenerate Schrödinger witness ($p_+ = p_- = 0$):** $\psi(\theta) = \cos\theta$,
$\lambda = 2$. -/
theorem schrodinger_nondegenerate_witness {I₁ hbar : ℝ} (hI₁ : I₁ ≠ 0) (hhbar : hbar ≠ 0) :
    IsConfluentHeunTrigEigenfn I₁ 0 0 0 0 2 Real.cos (Set.Ioo 0 Real.pi) ∧
      IsTimeDepConfluentHeunSchrodingerOn I₁ hbar 0 0 0 0
        (fun θ t ↦ Complex.exp (-Complex.I * 2 * (t : ℂ) / (hbar : ℂ)) * (Real.cos θ : ℂ))
        (Set.Ioo 0 Real.pi) Set.univ := by
  have heig : IsConfluentHeunTrigEigenfn I₁ 0 0 0 0 2 Real.cos (Set.Ioo 0 Real.pi) := by
    refine ⟨isOpen_Ioo, Real.contDiff_cos.contDiffOn,
      fun θ hθ ↦ (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne', fun θ hθ ↦ ?_⟩
    have hsin := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
    have h1 : deriv Real.cos = fun ϑ ↦ -Real.sin ϑ := funext fun ϑ ↦ (Real.hasDerivAt_cos ϑ).deriv
    have h2 : deriv (deriv Real.cos) θ = -Real.cos θ := by
      rw [h1]; exact ((Real.hasDerivAt_sin θ).fun_neg).deriv
    have hd : DifferentiableAt ℝ (deriv Real.cos) θ := by
      rw [h1]; exact Real.differentiableAt_sin.neg
    rw [confluentHeunTrigOp_eq hsin hd, h2, h1]; field_simp [hsin]; ring
  exact ⟨heig, by
    simpa using isTimeDepConfluentHeunSchrodingerOn_of_eigenfn hI₁ hhbar isOpen_univ heig⟩

/-- **Non-degenerate Schrödinger witness ($p_+ = p_- = 1$):** $\psi(\theta) = \sin^2\theta$,
$\lambda = 6$. -/
theorem schrodinger_nonzero_momenta_witness {I₁ hbar : ℝ} (hI₁ : I₁ ≠ 0) (hhbar : hbar ≠ 0) :
    IsConfluentHeunTrigEigenfn I₁ 0 0 1 1 6 (fun θ ↦ Real.sin θ ^ 2) (Set.Ioo 0 Real.pi) ∧
      IsTimeDepConfluentHeunSchrodingerOn I₁ hbar 0 0 1 1
        (fun θ t ↦ Complex.exp (-Complex.I * 6 * (t : ℂ) / (hbar : ℂ)) *
          ((Real.sin θ ^ 2 : ℝ) : ℂ)) (Set.Ioo 0 Real.pi) Set.univ := by
  have heig : IsConfluentHeunTrigEigenfn I₁ 0 0 1 1 6 (fun θ ↦ Real.sin θ ^ 2)
      (Set.Ioo 0 Real.pi) := by
    refine ⟨isOpen_Ioo, (Real.contDiff_sin.pow 2).contDiffOn,
      fun θ hθ ↦ (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne', fun θ hθ ↦ ?_⟩
    have hsin := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
    have heq : (fun ϑ ↦ Real.sin ϑ ^ 2) = fun ϑ ↦ (fun z : ℝ ↦ 1 - z ^ 2) (Real.cos ϑ) := by
      ext ϑ; linarith [Real.sin_sq_add_cos_sq ϑ]
    have hcd : ContDiffAt ℝ 2 (fun z : ℝ ↦ 1 - z ^ 2) (Real.cos θ) :=
      (contDiff_const.sub (contDiff_id.pow 2)).contDiffAt
    have hd1 : deriv (fun z : ℝ ↦ 1 - z ^ 2) = fun z ↦ -2 * z := funext fun z ↦
      (((hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_pow 2 z)).congr_deriv (by ring)).deriv
    have hd2 : deriv (deriv (fun z : ℝ ↦ 1 - z ^ 2)) (Real.cos θ) = -2 := by
      rw [hd1]
      exact ((hasDerivAt_id (Real.cos θ)).const_mul (-2 : ℝ)).congr_deriv (by ring) |>.deriv
    have hdu : DifferentiableAt ℝ (deriv (fun z : ℝ ↦ 1 - z ^ 2)) (Real.cos θ) := by
      rw [hd1]; exact differentiableAt_id.const_mul (-2)
    have h1p : 1 + Real.cos θ ≠ 0 := (cos_mem_Ioo hθ.1 hθ.2).1 |> fun h ↦ by linarith
    have h1m : 1 - Real.cos θ ≠ 0 := (cos_mem_Ioo hθ.1 hθ.2).2 |> fun h ↦ by linarith
    rw [heq, confluentHeunTrigOp_comp_cos hsin hcd, confluentHeunAlgOp_eq hdu, hd2, hd1]
    dsimp only; field_simp [h1p, h1m]; ring
  exact ⟨heig, by
    simpa using isTimeDepConfluentHeunSchrodingerOn_of_eigenfn hI₁ hhbar isOpen_univ heig⟩

/-- **Non-degenerate algebraic $z$-$P_V$ witnesses:** $z = \cos\tau$, $z \equiv 0$, and
$z = \tanh(e^\tau)$. -/
theorem zPainleveV_nondegenerate_witness :
    IsZPainleveVOn 0 0 0 0 Real.cos (Set.Ioo 0 Real.pi) ∧
      IsZPainleveVOn (-1) (-1) 0 1 (fun _ ↦ 0) Set.univ ∧
      IsZPainleveVOn 0 0 2 (-2) (fun τ ↦ Real.tanh (Real.exp τ)) Set.univ := by
  refine ⟨?_, ?_, zPainleveV_tanh_exp_witness⟩
  · exact (show (fun τ : ℝ ↦ Real.cos (id τ)) = Real.cos from rfl) ▸
      isTrigPainleveVOn_id_free_Ioo.isZPainleveVOn_cos
  · exact (show (fun _ : ℝ ↦ Real.cos (Real.pi / 2)) = fun _ ↦ (0 : ℝ) from
      funext fun _ ↦ Real.cos_pi_div_two) ▸
      isTrigPainleveVOn_const_pi_div_two_univ.isZPainleveVOn_cos

end TimeDepSchrodinger

end Papers.arxiv_2310_05533
