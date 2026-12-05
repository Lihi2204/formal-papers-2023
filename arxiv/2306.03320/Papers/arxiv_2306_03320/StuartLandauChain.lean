module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "A parametrisation method for high-order phase reduction in coupled oscillator
   networks", arXiv:2306.03320 (v1), https://arxiv.org/abs/2306.03320. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2306_03320.FloquetProducts
public import Papers.arxiv_2306_03320.HomologicalEquations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Three-Oscillator Stuart–Landau Chain: First- and Second-Order Phase Reduction

Formalization of Section 6 (`\eqref{3stuartlandau}`, first-order solve, `\eqref{D2Omega}`,
`U₂^{1st}`, `U₂^{2nd}`, `\eqref{AB}`/`\eqref{ABagain}`, and `\eqref{f23}`) of
`arXiv:2306.03320v1`, verified under standard Lean axioms.

## Main declarations

* `cosLift`, `sinLift`, `chainF0`, `chainF1`, `chainE0`, `chainOmega`, `chainN`, `chainL`,
  `chainProj`, `chain_isNormallyHyperbolicWith`: uncoupled three-oscillator chain setup, normal
  hyperbolicity, and oblique projection.
* `chainU1`, `chainG1`, `chainV1`, `chainH1`, `chainE1`, `chain_linearizedConjugacyOp1`:
  first-order tangential and normal homological solutions with ${\bf f}_1 = 0$.
* `chainT1`, `chainT2`, `chainU2First`, `chainU2Second`, `chainA`, `chainB`, `chainF2`, `chainG2`,
  `chain_tangentialRHS2`, `torusDirDeriv_chainG2_add_chainF2`, `isNormalFormToOrder_chainF2`:
  second-order quadratic splitting, coupling constants $A$ and $B$, and second-order resonant
  normal form ${\bf f}_2$.

## Source correspondence

* `\eqref{3stuartlandau}` and unperturbed setup (L1057–1078): `chainF0`, `chainF1`, `chainE0`,
  `chainOmega`, `chainN`, `chainL`, `chainProj`, `chain_isNormallyHyperbolicWith`.
* First tangential and normal homological equations (L1104–1150): `chainU1`, `chainG1`, `chainV1`,
  `chainH1`, `chainE1`, `chain_linearizedConjugacyOp1`.
* Second-order terms `\eqref{D2Omega}`, `\eqref{AB}`, `\eqref{ABagain}`, `\eqref{f23}`
  (L1152–1241): `chainT1`, `chainT2`, `chainU2First`, `chainU2Second`, `chainA`, `chainB`,
  `chainF2`, `chainG2`, `chain_tangentialRHS2`, `torusDirDeriv_chainG2_add_chainF2`,
  `isNormalFormToOrder_chainF2`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Real Matrix

namespace Papers.arxiv_2306_03320

open ContinuousLinearMap (comp_apply id_apply proj proj_apply)
open Matrix (cons_val_zero cons_val_one cons_val_two)

private theorem vec2_eq {a b : Vec 2} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b :=
  funext (Fin.forall_fin_two.2 ⟨h0, h1⟩)
private theorem vec3_eq {a b : Vec 3} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) :
    a = b := funext fun i ↦ by fin_cases i <;> assumption
private theorem forall_fin_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
private theorem vec3_eval0 {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private theorem vec3_eval1 {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private theorem vec3_eval2 {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

private theorem isSmoothOnTorus_fin3 {f : Torus2Pi 3 → Vec 3}
    (h0 : IsSmoothOnTorus (fun φ ↦ f φ 0)) (h1 : IsSmoothOnTorus (fun φ ↦ f φ 1))
    (h2 : IsSmoothOnTorus (fun φ ↦ f φ 2)) : IsSmoothOnTorus f :=
  isSmoothOnTorus_pi_iff.2 fun j ↦ by fin_cases j <;> assumption

/-! ### 1. Periodic trigonometric lifts and Fourier modes on `Torus2Pi m` -/

/-- Lift of $\cos$ to `AddCircle (2 * π)`. -/
@[expose] noncomputable def cosLift (θ : AddCircle (2 * π)) : ℝ :=
  let _ : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩; AddCircle.liftIco (2 * π) 0 Real.cos θ

/-- Lift of $\sin$ to `AddCircle (2 * π)`. -/
@[expose] noncomputable def sinLift (θ : AddCircle (2 * π)) : ℝ :=
  let _ : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩; AddCircle.liftIco (2 * π) 0 Real.sin θ

@[simp, grind =] theorem cosLift_coe (t : ℝ) : cosLift (t : AddCircle (2 * π)) = Real.cos t :=
  liftIco_twoPi_coe_of_periodic Real.cos_periodic t
@[simp, grind =] theorem sinLift_coe (t : ℝ) : sinLift (t : AddCircle (2 * π)) = Real.sin t :=
  liftIco_twoPi_coe_of_periodic Real.sin_periodic t

private theorem addCircle_two_nsmul_coe (a : ℝ) :
    (2 : ℕ) • (a : AddCircle (2 * π)) = ((2 * a : ℝ) : AddCircle (2 * π)) := by
  rw [two_nsmul, ← AddCircle.coe_add, ← two_mul]

/-- Evaluation of `cosLift` on the difference of two `torusCoe` coordinates. -/
theorem cosLift_torusCoe_sub {m : ℕ} (x : Vec m) (i j : Fin m) :
    cosLift (torusCoe x i - torusCoe x j) = Real.cos (x i - x j) := by
  rw [torusCoe_apply, torusCoe_apply, ← AddCircle.coe_sub, cosLift_coe]
/-- Evaluation of `sinLift` on the difference of two `torusCoe` coordinates. -/
theorem sinLift_torusCoe_sub {m : ℕ} (x : Vec m) (i j : Fin m) :
    sinLift (torusCoe x i - torusCoe x j) = Real.sin (x i - x j) := by
  rw [torusCoe_apply, torusCoe_apply, ← AddCircle.coe_sub, sinLift_coe]
private theorem cosLift_two_smul_torusCoe_sub {m : ℕ} (x : Vec m) (i j : Fin m) :
    cosLift (2 • (torusCoe x i - torusCoe x j)) = Real.cos (2 * (x i - x j)) := by
  rw [torusCoe_apply, torusCoe_apply, ← AddCircle.coe_sub, addCircle_two_nsmul_coe, cosLift_coe]
private theorem sinLift_two_smul_torusCoe_sub {m : ℕ} (x : Vec m) (i j : Fin m) :
    sinLift (2 • (torusCoe x i - torusCoe x j)) = Real.sin (2 * (x i - x j)) := by
  rw [torusCoe_apply, torusCoe_apply, ← AddCircle.coe_sub, addCircle_two_nsmul_coe, sinLift_coe]
private theorem cosLift_add_sub_two_smul_torusCoe (x : Vec 3) :
    cosLift (torusCoe x 0 + torusCoe x 2 - 2 • torusCoe x 1) = Real.cos (x 0 + x 2 - 2 * x 1) := by
  rw [torusCoe_apply, torusCoe_apply, torusCoe_apply, ← AddCircle.coe_add,
    addCircle_two_nsmul_coe, ← AddCircle.coe_sub, cosLift_coe]
private theorem sinLift_add_sub_two_smul_torusCoe (x : Vec 3) :
    sinLift (torusCoe x 0 + torusCoe x 2 - 2 • torusCoe x 1) = Real.sin (x 0 + x 2 - 2 * x 1) := by
  rw [torusCoe_apply, torusCoe_apply, torusCoe_apply, ← AddCircle.coe_add,
    addCircle_two_nsmul_coe, ← AddCircle.coe_sub, sinLift_coe]

private theorem sum_zsmul_torusCoe {m : ℕ} (k : Fin m → ℤ) (x : Vec m) :
    ∑ i, k i • torusCoe x i = ((∑ i, (k i : ℝ) * x i : ℝ) : AddCircle (2 * π)) := by
  have h1 (i : Fin m) : k i • torusCoe x i =
      QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * π)) ((k i : ℝ) * x i) := by
    change k i • (x i : AddCircle (2 * π)) = _
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]; rfl
  simp_rw [h1]; rw [← map_sum]; rfl

private theorem torusDirDeriv_pi_apply {m p : ℕ} (ω : Vec m) {f : Torus2Pi m → Vec p}
    (hf : IsSmoothOnTorus f) (φ : Torus2Pi m) (j : Fin p) :
    torusDirDeriv ω f φ j = torusDirDeriv ω (fun ψ ↦ f ψ j) φ :=
  (congrFun (torusDirDeriv_clm_comp ω (proj j) (hf.differentiable (by simp))) φ).symm

private theorem trig3_of_mode (ω : Vec 3) (k : Fin 3 → ℤ) {θ : Torus2Pi 3 → AddCircle (2 * π)}
    {f : ℝ} (hθ : ∀ φ, ∑ r, k r • φ r = θ φ) (hf : comboFreq ω k = f) (a b : ℝ) :
    IsSmoothOnTorus (fun φ : Torus2Pi 3 ↦ a * cosLift (θ φ) + b * sinLift (θ φ)) ∧
      torusDirDeriv ω (fun φ : Torus2Pi 3 ↦ a * cosLift (θ φ) + b * sinLift (θ φ)) = fun φ ↦
        f * (b * cosLift (θ φ) - a * sinLift (θ φ)) := by
  let L : Vec 3 →L[ℝ] ℝ := ∑ i : Fin 3, (k i : ℝ) • (proj i : Vec 3 →L[ℝ] ℝ)
  have hL (y : Vec 3) : ∑ i, (k i : ℝ) * y i = L y := by
    simp only [L, sum_apply, smul_apply, proj_apply, smul_eq_mul]
  have hlift : torusLift (fun φ : Torus2Pi 3 ↦
      a * cosLift (∑ i, k i • φ i) + b * sinLift (∑ i, k i • φ i)) =
      (fun t : ℝ ↦ a * Real.cos t + b * Real.sin t) ∘ ⇑L := funext fun y ↦ by
    simp only [torusLift_apply, sum_zsmul_torusCoe, cosLift_coe, sinLift_coe,
      Function.comp_apply, hL]
  have hsm : IsSmoothOnTorus (fun φ : Torus2Pi 3 ↦
      a * cosLift (∑ i, k i • φ i) + b * sinLift (∑ i, k i • φ i)) := by
    rw [isSmoothOnTorus_def, hlift]
    exact ((contDiff_const.mul (Real.contDiff_cos.of_le le_top)).add
      (contDiff_const.mul (Real.contDiff_sin.of_le le_top))).comp L.contDiff
  have hder : torusDirDeriv ω (fun φ : Torus2Pi 3 ↦
      a * cosLift (∑ i, k i • φ i) + b * sinLift (∑ i, k i • φ i)) = fun φ ↦
      comboFreq ω k * (b * cosLift (∑ i, k i • φ i) - a * sinLift (∑ i, k i • φ i)) := by
    funext φ; obtain ⟨x, rfl⟩ := surjective_torusCoe φ
    have hd : HasDerivAt (fun t : ℝ ↦ a * Real.cos t + b * Real.sin t)
        (b * Real.cos (L x) - a * Real.sin (L x)) (L x) :=
      (((Real.hasDerivAt_cos (L x)).const_mul a).add
        ((Real.hasDerivAt_sin (L x)).const_mul b)).congr_deriv (by ring)
    rw [torusDirDeriv_torusCoe ω (hsm.differentiable (by simp) x), hlift,
      (hd.hasFDerivAt.comp x L.hasFDerivAt).fderiv, comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, sum_zsmul_torusCoe, cosLift_coe,
      sinLift_coe, ← hL, comboFreq_def]
    simp only [L, sum_apply, smul_apply, proj_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ mul_comm (k i : ℝ) (ω i)]
  simp_rw [hθ, hf] at hsm hder; exact ⟨hsm, hder⟩

private theorem trig3_zsmul_sub (ω : Vec 3) (c : ℤ) (i j : Fin 3) (a b : ℝ) :
    IsSmoothOnTorus (fun φ : Torus2Pi 3 ↦
        a * cosLift (c • (φ i - φ j)) + b * sinLift (c • (φ i - φ j))) ∧
      torusDirDeriv ω (fun φ : Torus2Pi 3 ↦
        a * cosLift (c • (φ i - φ j)) + b * sinLift (c • (φ i - φ j))) = fun φ ↦
        (c : ℝ) * (ω i - ω j) *
          (b * cosLift (c • (φ i - φ j)) - a * sinLift (c • (φ i - φ j))) :=
  trig3_of_mode ω (c • fun r ↦ (if r = i then (1 : ℤ) else 0) - (if r = j then 1 else 0))
    (fun φ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_zsmul, ← Finset.smul_sum]; congr 1
      fin_cases i <;> fin_cases j <;> simp only [Fin.sum_univ_three] <;> norm_num <;> abel)
    (by fin_cases i <;> fin_cases j <;>
      simp only [comboFreq_def, Fin.sum_univ_three, Pi.smul_apply] <;> norm_num <;> ring) a b
private theorem trig3_sub (ω : Vec 3) (i j : Fin 3) (a b : ℝ) :
    IsSmoothOnTorus (fun φ : Torus2Pi 3 ↦ a * cosLift (φ i - φ j) + b * sinLift (φ i - φ j)) ∧
      torusDirDeriv ω (fun φ : Torus2Pi 3 ↦ a * cosLift (φ i - φ j) + b * sinLift (φ i - φ j)) =
        fun φ ↦ (ω i - ω j) * (b * cosLift (φ i - φ j) - a * sinLift (φ i - φ j)) := by
  simpa only [one_zsmul, Int.cast_one, one_mul] using trig3_zsmul_sub ω 1 i j a b
private theorem trig3_two_sub (ω : Vec 3) (i j : Fin 3) (a b : ℝ) :
    IsSmoothOnTorus (fun φ : Torus2Pi 3 ↦
        a * cosLift (2 • (φ i - φ j)) + b * sinLift (2 • (φ i - φ j))) ∧
      torusDirDeriv ω (fun φ : Torus2Pi 3 ↦
        a * cosLift (2 • (φ i - φ j)) + b * sinLift (2 • (φ i - φ j))) = fun φ ↦
        2 * (ω i - ω j) * (b * cosLift (2 • (φ i - φ j)) - a * sinLift (2 • (φ i - φ j))) := by
  have h2 (θ : AddCircle (2 * π)) : (2 : ℤ) • θ = 2 • θ := by rw [two_zsmul, two_nsmul]
  simpa only [h2, Int.cast_ofNat] using trig3_zsmul_sub ω 2 i j a b
private theorem trig3_sum_sub_two (ω : Vec 3) (a b : ℝ) :
    IsSmoothOnTorus (fun φ : Torus2Pi 3 ↦
        a * cosLift (φ 0 + φ 2 - 2 • φ 1) + b * sinLift (φ 0 + φ 2 - 2 • φ 1)) ∧
      torusDirDeriv ω (fun φ : Torus2Pi 3 ↦
        a * cosLift (φ 0 + φ 2 - 2 • φ 1) + b * sinLift (φ 0 + φ 2 - 2 • φ 1)) = fun φ ↦
        (ω 0 + ω 2 - 2 * ω 1) *
          (b * cosLift (φ 0 + φ 2 - 2 • φ 1) - a * sinLift (φ 0 + φ 2 - 2 • φ 1)) :=
  trig3_of_mode ω ![1, -2, 1] (fun φ ↦ by
      simp only [Fin.sum_univ_three, vec3_eval0, vec3_eval1, vec3_eval2, one_zsmul, neg_zsmul]
      abel)
    (by simp only [comboFreq_def, Fin.sum_univ_three, vec3_eval0, vec3_eval1, vec3_eval2,
      Int.cast_one, Int.cast_neg, Int.cast_ofNat]; ring) a b

/-! ### 2. Section 6 setup: uncoupled 3-oscillator chain and coupling field -/

/-- Parameter vector $(\alpha, a, \alpha)$ for the 3-oscillator Stuart–Landau chain. -/
@[expose] def chainAlpha (α a : ℝ) : Fin 3 → ℝ := ![α, a, α]
/-- Parameter vector $(\beta, b, \beta)$ for the 3-oscillator Stuart–Landau chain. -/
@[expose] def chainBeta (β b : ℝ) : Fin 3 → ℝ := ![β, b, β]
/-- Parameter vector $(\gamma, c, \gamma)$ for the 3-oscillator Stuart–Landau chain. -/
@[expose] def chainGamma (γ c : ℝ) : Fin 3 → ℝ := ![γ, c, γ]
/-- Parameter vector $(\delta, d, \delta)$ for the 3-oscillator Stuart–Landau chain. -/
@[expose] def chainDelta (δ d : ℝ) : Fin 3 → ℝ := ![δ, d, δ]

@[simp, grind =] theorem chainAlpha_apply (α a : ℝ) : chainAlpha α a = ![α, a, α] := rfl
@[simp, grind =] theorem chainBeta_apply (β b : ℝ) : chainBeta β b = ![β, b, β] := rfl
@[simp, grind =] theorem chainGamma_apply (γ c : ℝ) : chainGamma γ c = ![γ, c, γ] := rfl
@[simp, grind =] theorem chainDelta_apply (δ d : ℝ) : chainDelta δ d = ![δ, d, δ] := rfl

private def IsDetunedChain (α β γ δ a b c d : ℝ) : Prop :=
  α * γ < 0 ∧ a * c < 0 ∧ β * γ - α * δ ≠ 0 ∧ b * c - a * d ≠ 0 ∧
    stuartLandauFreq α β γ δ ≠ stuartLandauFreq a b c d

private theorem IsDetunedChain.gamma_ne {α β γ δ a b c d : ℝ}
    (hp : IsDetunedChain α β γ δ a b c d) : γ ≠ 0 := right_ne_zero_of_mul hp.1.ne
private theorem IsDetunedChain.c_ne {α β γ δ a b c d : ℝ}
    (hp : IsDetunedChain α β γ δ a b c d) : c ≠ 0 := right_ne_zero_of_mul hp.2.1.ne
private theorem IsDetunedChain.freq_sub_ne {α β γ δ a b c d : ℝ}
    (hp : IsDetunedChain α β γ δ a b c d) :
    stuartLandauFreq α β γ δ - stuartLandauFreq a b c d ≠ 0 := sub_ne_zero.2 hp.2.2.2.2
private theorem IsDetunedChain.denom1_ne {α β γ δ a b c d : ℝ}
    (hp : IsDetunedChain α β γ δ a b c d) :
    4 * α ^ 2 + (stuartLandauFreq α β γ δ - stuartLandauFreq a b c d) ^ 2 ≠ 0 :=
  (add_pos_of_pos_of_nonneg (by positivity [left_ne_zero_of_mul hp.1.ne]) (sq_nonneg _)).ne'
private theorem IsDetunedChain.denom2_ne {α β γ δ a b c d : ℝ}
    (hp : IsDetunedChain α β γ δ a b c d) :
    4 * a ^ 2 + (stuartLandauFreq α β γ δ - stuartLandauFreq a b c d) ^ 2 ≠ 0 :=
  (add_pos_of_pos_of_nonneg (by positivity [left_ne_zero_of_mul hp.2.1.ne]) (sq_nonneg _)).ne'

/-- Uncoupled vector field ${\bf F}_0$ of the 3-oscillator Stuart–Landau chain. -/
@[expose] def chainF0 (α β γ δ a b c d : ℝ) : Vec (∑ _ : Fin 3, 2) → Vec (∑ _ : Fin 3, 2) :=
  stuartLandauProductField (chainAlpha α a) (chainBeta β b) (chainGamma γ c) (chainDelta δ d)

/-- Linear coupling vector field ${\bf F}_1(z_1, z_2, z_3) = (z_2, z_1, z_2)$ of the chain. -/
@[expose] noncomputable def chainF1 (x : Vec (∑ _ : Fin 3, 2)) : Vec (∑ _ : Fin 3, 2) :=
  let z := (flattenEquiv (fun _ : Fin 3 ↦ 2)).symm x
  flattenEquiv (fun _ : Fin 3 ↦ 2) ![z 1, z 0, z 1]

@[simp, grind =] theorem chainF1_apply (x : Vec (∑ _ : Fin 3, 2)) :
    chainF1 x = flattenEquiv (fun _ : Fin 3 ↦ 2)
      ![(flattenEquiv (fun _ : Fin 3 ↦ 2)).symm x 1,
        (flattenEquiv (fun _ : Fin 3 ↦ 2)).symm x 0,
        (flattenEquiv (fun _ : Fin 3 ↦ 2)).symm x 1] := rfl

private noncomputable def chainF1CLM : Vec (∑ _ : Fin 3, 2) →L[ℝ] Vec (∑ _ : Fin 3, 2) :=
  (flattenEquiv (fun _ : Fin 3 ↦ 2)).toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi ![proj 1, proj 0, proj 1]).comp
      (flattenEquiv (fun _ : Fin 3 ↦ 2)).symm.toContinuousLinearMap)
private theorem chainF1CLM_eq : ⇑chainF1CLM = chainF1 := funext fun _ ↦
  congrArg (flattenEquiv (fun _ : Fin 3 ↦ 2)) (funext fun j ↦ by fin_cases j <;> rfl)
/-- Smoothness of the linear coupling vector field `chainF1`. -/
theorem chainF1_contDiff : ContDiff ℝ (⊤ : ℕ∞) chainF1 := chainF1CLM_eq ▸ chainF1CLM.contDiff
/-- Fréchet derivative of the linear coupling vector field `chainF1`. -/
theorem chainF1_fderiv (x v : Vec (∑ _ : Fin 3, 2)) : fderiv ℝ chainF1 x v = chainF1 v := by
  rw [← chainF1CLM_eq, chainF1CLM.fderiv]

/-- Perturbation-series coefficients ${\bf F}_r$ for the coupled 3-oscillator chain. -/
@[expose] noncomputable def chainFCoeff (α β γ δ a b c d : ℝ) :
    ℕ → Vec (∑ _ : Fin 3, 2) → Vec (∑ _ : Fin 3, 2)
  | 0 => chainF0 α β γ δ a b c d | 1 => chainF1 | _ + 2 => 0

@[simp] theorem chainFCoeff_zero (α β γ δ a b c d : ℝ) :
    chainFCoeff α β γ δ a b c d 0 = chainF0 α β γ δ a b c d := rfl
@[simp] theorem chainFCoeff_one (α β γ δ a b c d : ℝ) :
    chainFCoeff α β γ δ a b c d 1 = chainF1 := rfl
@[simp] theorem chainFCoeff_add_two (α β γ δ a b c d : ℝ) (n : ℕ) :
    chainFCoeff α β γ δ a b c d (n + 2) = 0 := rfl

/-- Smoothness of each perturbation-series coefficient `chainFCoeff ... r`. -/
theorem chainFCoeff_contDiff (α β γ δ a b c d : ℝ) (r : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (chainFCoeff α β γ δ a b c d r) := by
  rcases r with _ | _ | r
  exacts [stuartLandauProductField_contDiff _ _ _ _, chainF1_contDiff, contDiff_const]

/-- Unperturbed invariant 3-torus embedding $e_0(\phi) = (R_1 e^{i\phi_1}, R_2 e^{i\phi_2},
R_1 e^{i\phi_3})$. -/
@[expose] noncomputable def chainE0 (α γ a c : ℝ) : Torus2Pi 3 → Vec (∑ _ : Fin 3, 2) :=
  stuartLandauProductEmbedding (chainAlpha α a) (chainGamma γ c)
/-- Unperturbed frequency vector $\omega = (\omega_1, \omega_2, \omega_1)$ on `Torus2Pi 3`. -/
@[expose] def chainOmega (α β γ δ a b c d : ℝ) : Vec 3 :=
  stuartLandauProductFreq (chainAlpha α a) (chainBeta β b) (chainGamma γ c) (chainDelta δ d)
/-- Normal-bundle framing $N(\phi)$ for the 3-oscillator chain. -/
@[expose] noncomputable def chainN (γ δ c d : ℝ) :
    Torus2Pi 3 → Vec ((∑ _ : Fin 3, 2) - 3) →L[ℝ] Vec (∑ _ : Fin 3, 2) :=
  stuartLandauProductNormalFrame (chainGamma γ c) (chainDelta δ d)
/-- Floquet operator $L = \mathrm{diag}(-2\alpha, -2a, -2\alpha)$ for the 3-oscillator chain. -/
@[expose] noncomputable def chainL (α a : ℝ) :
    Vec ((∑ _ : Fin 3, 2) - 3) →L[ℝ] Vec ((∑ _ : Fin 3, 2) - 3) :=
  stuartLandauProductFloquetOp (chainAlpha α a)
/-- Explicit block-diagonal oblique projection $\pi(\phi)$ for the 3-oscillator chain. -/
@[expose] noncomputable def chainProj (γ δ c d : ℝ) (φ : Torus2Pi 3) :
    Vec (∑ _ : Fin 3, 2) →L[ℝ] Vec (∑ _ : Fin 3, 2) :=
  stuartLandauProductProj (chainGamma γ c) (chainDelta δ d) φ

/-- Explicit coordinate formula for `chainOmega`. -/
theorem chainOmega_eq (α β γ δ a b c d : ℝ) :
    chainOmega α β γ δ a b c d =
      ![stuartLandauFreq α β γ δ, stuartLandauFreq a b c d, stuartLandauFreq α β γ δ] :=
  vec3_eq rfl rfl rfl

/-- Explicit coordinate formula for `chainE0` on quotient representatives. -/
theorem chainE0_torusCoe (α γ a c : ℝ) (x : Vec 3) :
    chainE0 α γ a c (torusCoe x) = flattenEquiv (fun _ : Fin 3 ↦ 2)
      ![![stuartLandauRadius α γ * Real.cos (x 0), stuartLandauRadius α γ * Real.sin (x 0)],
        ![stuartLandauRadius a c * Real.cos (x 1), stuartLandauRadius a c * Real.sin (x 1)],
        ![stuartLandauRadius α γ * Real.cos (x 2), stuartLandauRadius α γ * Real.sin (x 2)]] := by
  rw [chainE0, stuartLandauProductEmbedding_torusCoe]
  exact congrArg (flattenEquiv (fun _ : Fin 3 ↦ 2)) (funext fun j ↦ by fin_cases j <;> rfl)

/-- Torus smoothness of the unperturbed 3-torus embedding `chainE0`. -/
theorem isSmoothOnTorus_chainE0 (α γ a c : ℝ) : IsSmoothOnTorus (chainE0 α γ a c) := by
  let p1 (j : Fin 3) : Vec 3 →L[ℝ] Vec 1 := ContinuousLinearMap.pi fun _ ↦ proj j
  rw [isSmoothOnTorus_def, show torusLift (chainE0 α γ a c) = ⇑(flattenEquiv (fun _ : Fin 3 ↦ 2)) ∘
    fun x : Vec 3 ↦ fun j ↦ torusLift (stuartLandauEmbedding (chainAlpha α a j)
      (chainGamma γ c j)) (p1 j x) from rfl]
  exact (flattenEquiv _).contDiff.comp (contDiff_pi.2 fun j ↦ ((isSmoothOnTorus_def _).1
    (stuartLandau_isSmoothOnTorus_embedding _ _)).comp ((p1 j).contDiff.of_le le_top))

/-- Torus smoothness of the normal-bundle framing `chainN`. -/
theorem isSmoothOnTorus_chainN (γ δ c d : ℝ) : IsSmoothOnTorus (chainN γ δ c d) := by
  let eNorm := mProductNormalEquiv (fun _ : Fin 3 ↦ 2) (fun _ ↦ by decide)
  let block : ((j : Fin 3) → (Vec 1 →L[ℝ] Vec 2)) →L[ℝ]
      (Vec ((∑ _ : Fin 3, 2) - 3) →L[ℝ] Vec (∑ _ : Fin 3, 2)) := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ (flattenEquiv (fun _ : Fin 3 ↦ 2)).toContinuousLinearMap.comp
        ((ContinuousLinearMap.pi fun j ↦ (A j).comp (proj j)).comp
          eNorm.symm.toContinuousLinearMap)
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ (flattenEquiv _).map_add _ _
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ (flattenEquiv _).map_smul _ _ }
  let p1 (j : Fin 3) : Vec 3 →L[ℝ] Vec 1 := ContinuousLinearMap.pi fun _ ↦ proj j
  rw [isSmoothOnTorus_def, show torusLift (chainN γ δ c d) = ⇑block ∘ fun x : Vec 3 ↦ fun j ↦
    torusLift (stuartLandauNormalFrame (chainGamma γ c j) (chainDelta δ d j)) (p1 j x) from rfl]
  exact block.contDiff.comp (contDiff_pi.2 fun j ↦ ((isSmoothOnTorus_def _).1
    (stuartLandau_isSmoothOnTorus_normalFrame _ _)).comp (p1 j).contDiff)

/-- Reducibility and normal hyperbolicity of the unperturbed 3-torus of the Stuart–Landau chain. -/
theorem chain_isNormallyHyperbolicWith {α β γ δ a b c d : ℝ}
    (hαγ : α * γ < 0) (hac : a * c < 0) (hω₁ : β * γ - α * δ ≠ 0) (hω₂ : b * c - a * d ≠ 0) :
    IsNormallyHyperbolicWith (chainF0 α β γ δ a b c d) (chainE0 α γ a c)
      (chainOmega α β γ δ a b c d) (chainN γ δ c d) (chainL α a) :=
  stuartLandauProduct_isNormallyHyperbolicWith _ _ _ _
    (fun j ↦ by fin_cases j <;> [exact hαγ; exact hac; exact hαγ])
    (fun j h ↦ by
      fin_cases j
      · exact hω₁ (by change α * δ - β * γ = 0 at h; linear_combination -h)
      · exact hω₂ (by change a * d - b * c = 0 at h; linear_combination -h)
      · exact hω₁ (by change α * δ - β * γ = 0 at h; linear_combination -h))

/-- Agreement of the explicit block-diagonal projection `chainProj` with `torusObliqueProj`. -/
theorem chainProj_eq_torusObliqueProj {α γ δ a c d : ℝ} (hαγ : α * γ < 0) (hac : a * c < 0)
    (φ : Torus2Pi 3) :
    chainProj γ δ c d φ = torusObliqueProj (chainE0 α γ a c) (chainN γ δ c d) φ :=
  (stuartLandauProduct_torusObliqueProj _ _ _
    (fun j ↦ by fin_cases j <;> [exact hαγ; exact hac; exact hαγ]) φ).symm

/-! ### 3. Coordinate bridge for oblique projections and normal framing -/

/-- Canonical embedding of `Vec 3` into `Vec ((∑ _ : Fin 3, 2) - 3)`. -/
@[expose] noncomputable def chainNormalVec (v : Vec 3) : Vec ((∑ _ : Fin 3, 2) - 3) :=
  mProductNormalEquiv (fun _ : Fin 3 ↦ 2) (fun _ ↦ by decide) (fun j _ ↦ v j)

private noncomputable def chainNormalCLM : Vec 3 →L[ℝ] Vec ((∑ _ : Fin 3, 2) - 3) :=
  (mProductNormalEquiv (fun _ : Fin 3 ↦ 2) (fun _ ↦ by decide)).toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun _ ↦ proj j)

private theorem chainN_chainNormalVec (γ δ c d : ℝ) (φ : Torus2Pi 3) (v : Vec 3) :
    chainN γ δ c d φ (chainNormalVec v) = flattenEquiv (fun _ : Fin 3 ↦ 2)
      (fun j ↦ stuartLandauNormalFrame (chainGamma γ c j) (chainDelta δ d j)
        (fun _ ↦ φ j) (fun _ ↦ v j)) := by
  simp only [chainN, stuartLandauProductNormalFrame_apply, chainNormalVec,
    ContinuousLinearEquiv.symm_apply_apply]

private theorem chainL_chainNormalVec (α a : ℝ) (v : Vec 3) :
    chainL α a (chainNormalVec v) = chainNormalVec (fun j ↦ -2 * chainAlpha α a j * v j) := by
  simp only [chainL, stuartLandauProductFloquetOp_apply, chainNormalVec,
    ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg (mProductNormalEquiv (fun _ : Fin 3 ↦ 2) _) (funext fun j ↦ funext fun i ↦ by
    fin_cases i; simp only [stuartLandauFloquetOp_apply, Pi.smul_apply, smul_eq_mul])

private noncomputable def slProjCoord (γ δ R θ : ℝ) (w : Vec 2) : ℝ :=
  (Real.cos θ * w 1 - Real.sin θ * w 0 - (δ / γ) * (Real.cos θ * w 0 + Real.sin θ * w 1)) / R

private theorem slProjCoord_rot (γ δ R θ ψ : ℝ) (u : Vec 2) :
    slProjCoord γ δ R θ (rot2CLM ψ u) = ((u 1 - (δ / γ) * u 0) * Real.cos (ψ - θ) +
      (u 0 + (δ / γ) * u 1) * Real.sin (ψ - θ)) / R := by
  simp only [slProjCoord, rot2CLM_apply, cons_val_zero, cons_val_one, Real.cos_sub, Real.sin_sub]
  ring

private theorem slProjCoord_rot_mul {γ δ R θ ψ : ℝ} (hR : R ≠ 0) (u₀ u₁ : ℝ) :
    slProjCoord γ δ R θ (rot2CLM ψ ![R * u₀, R * u₁]) =
      (u₁ - (δ / γ) * u₀) * Real.cos (ψ - θ) + (u₀ + (δ / γ) * u₁) * Real.sin (ψ - θ) := by
  rw [slProjCoord_rot]; simp only [cons_val_zero, cons_val_one]; field_simp [hR]

private theorem rot2CLM_inj (θ : ℝ) : Function.Injective (rot2CLM θ) :=
  Function.LeftInverse.injective (g := rot2CLM (-θ)) fun v ↦ by
    rw [← comp_apply, rot2CLM_comp, neg_add_cancel, rot2CLM_zero, id_apply]

private theorem stuartLandauProj_eq_torusDeriv_iff {α γ δ : ℝ} (hαγ : α * γ < 0) (θ : ℝ)
    (v : Vec 2) (u : ℝ) : stuartLandauProj γ δ (torusCoe (fun _ ↦ θ)) v =
      torusDeriv (stuartLandauEmbedding α γ) (torusCoe (fun _ ↦ θ)) (fun _ ↦ u) ↔
      slProjCoord γ δ (stuartLandauRadius α γ) θ v = u := by
  have hR := (stuartLandauRadius_pos hαγ).ne'
  rw [stuartLandauProj_torusCoe, stuartLandauEmbedding_torusDeriv, rotTorus_torusCoe,
    comp_apply, comp_apply, ← map_smul, (rot2CLM_inj θ).eq_iff, funext_iff, Fin.forall_fin_two]
  simp only [stuartLandauProj0_apply, rot2CLM_apply, Pi.smul_apply, smul_eq_mul, cons_val_zero,
    cons_val_one, Real.cos_neg, Real.sin_neg, slProjCoord]
  exact ⟨fun ⟨_, h1⟩ ↦ (div_eq_iff hR).2 (by linear_combination h1),
    fun h ↦ ⟨by ring, by rw [← h, div_mul_cancel₀ _ hR]; ring⟩⟩

private theorem chainProj_flatten_eq_torusDeriv_iff {α γ δ a c d : ℝ} (hαγ : α * γ < 0)
    (hac : a * c < 0) (x : Vec 3) (v : Fin 3 → Vec 2) (u : Vec 3) :
    chainProj γ δ c d (torusCoe x) (flattenEquiv (fun _ : Fin 3 ↦ 2) v) =
      torusDeriv (chainE0 α γ a c) (torusCoe x) u ↔
      slProjCoord γ δ (stuartLandauRadius α γ) (x 0) (v 0) = u 0 ∧
        slProjCoord c d (stuartLandauRadius a c) (x 1) (v 1) = u 1 ∧
        slProjCoord γ δ (stuartLandauRadius α γ) (x 2) (v 2) = u 2 := by
  rw [chainProj, stuartLandauProductProj_apply, (flattenEquiv _).symm_apply_apply,
    chainE0, stuartLandauProductEmbedding_def, mProductEmbedding_torusDeriv _ (fun j ↦
      (stuartLandau_isSmoothOnTorus_embedding _ _).differentiable (by simp)),
    (flattenEquiv _).injective.eq_iff, funext_iff, forall_fin_three]
  simp only [show ∀ j : Fin 3, (fun _ : Fin 1 ↦ torusCoe x j) = torusCoe (fun _ ↦ x j) from
    fun _ ↦ rfl, chainAlpha_apply, chainGamma_apply, chainDelta_apply, vec3_eval0, vec3_eval1,
    vec3_eval2, stuartLandauProj_eq_torusDeriv_iff hαγ, stuartLandauProj_eq_torusDeriv_iff hac]

private theorem sl_split_torusDeriv_add_normal {α₀ γ₀ δ₀ : ℝ} (hαγ₀ : α₀ * γ₀ < 0) (θ : ℝ)
    (z : Vec 2) (vz : ℝ) (hvz : (rot2CLM (-θ) z) 0 / γ₀ = vz) :
    z = torusDeriv (stuartLandauEmbedding α₀ γ₀) (torusCoe (fun _ ↦ θ))
        (fun _ ↦ slProjCoord γ₀ δ₀ (stuartLandauRadius α₀ γ₀) θ z) +
      stuartLandauNormalFrame γ₀ δ₀ (torusCoe (fun _ ↦ θ)) (fun _ ↦ vz) := by
  have hR₀ := (stuartLandauRadius_pos hαγ₀).ne'; have hγ₀ := right_ne_zero_of_mul hαγ₀.ne
  rw [stuartLandauEmbedding_torusDeriv, stuartLandauNormalFrame_torusCoe, rotTorus_torusCoe,
    ← map_smul, ← map_smul, ← map_add]
  refine rot2CLM_inj (-θ) ?_
  rw [← comp_apply (rot2CLM (-θ)), rot2CLM_comp, neg_add_cancel, rot2CLM_zero, id_apply]
  refine vec2_eq ?_ ?_ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val_zero,
    cons_val_one, rot2CLM_apply, Real.cos_neg, Real.sin_neg, slProjCoord, ← hvz]
  · field_simp [hγ₀]; ring
  · rw [div_mul_cancel₀ _ hR₀]; field_simp [hγ₀]; ring

private theorem chainNormalRHS_flatten {α β γ δ a b c d : ℝ}
    (hαγ : α * γ < 0) (hac : a * c < 0) (hω₁ : β * γ - α * δ ≠ 0) (hω₂ : b * c - a * d ≠ 0)
    (x : Vec 3) (w : Fin 3 → Vec 2) (v : Vec 3)
    (hw0 : (rot2CLM (-x 0) (w 0)) 0 / γ = v 0) (hw1 : (rot2CLM (-x 1) (w 1)) 0 / c = v 1)
    (hw2 : (rot2CLM (-x 2) (w 2)) 0 / γ = v 2) :
    normalHomologicalRHS (chainE0 α γ a c) (chainN γ δ c d)
      (fun _ ↦ flattenEquiv (fun _ : Fin 3 ↦ 2) w) (torusCoe x) = chainNormalVec v := by
  have htrans := (chain_isNormallyHyperbolicWith hαγ hac hω₁ hω₂).1.2.2.2.2.1
  have hG : flattenEquiv (fun _ : Fin 3 ↦ 2) w = torusDeriv (chainE0 α γ a c) (torusCoe x)
      (fun j ↦ slProjCoord (chainGamma γ c j) (chainDelta δ d j)
        (stuartLandauRadius (chainAlpha α a j) (chainGamma γ c j)) (x j) (w j)) +
      chainN γ δ c d (torusCoe x) (chainNormalVec v) := by
    rw [chainE0, stuartLandauProductEmbedding_def, mProductEmbedding_torusDeriv _ (fun j ↦
        (stuartLandau_isSmoothOnTorus_embedding _ _).differentiable (by simp)),
      chainN_chainNormalVec, ← map_add]
    refine congrArg (flattenEquiv _) (funext fun j ↦ ?_)
    fin_cases j
    · exact sl_split_torusDeriv_add_normal hαγ _ _ _ hw0
    · exact sl_split_torusDeriv_add_normal hac _ _ _ hw1
    · exact sl_split_torusDeriv_add_normal hαγ _ _ _ hw2
  have hp' := projectionprop (by decide : 3 ≤ ∑ _ : Fin 3, 2) (htrans (torusCoe x))
  rw [normalHomologicalRHS_def, torusObliqueProj_def, hG, map_add,
    ← ContinuousLinearMap.comp_apply, DFunLike.congr_fun hp'.2.2.1 _,
    ← ContinuousLinearMap.comp_apply, DFunLike.congr_fun hp'.2.2.2.1 _, zero_apply, add_zero,
    add_sub_cancel_left, clmPinv_apply_self_of_injective (htrans.injective_normal (by decide) _)]

/-! ### 4. First-order tangential and normal homological solve -/

/-- First-order tangential homological right-hand side $U_1(\phi)$. -/
@[expose] noncomputable def chainU1 (α γ δ a c d : ℝ) (φ : Torus2Pi 3) : Vec 3 :=
  let R₁ := stuartLandauRadius α γ; let R₂ := stuartLandauRadius a c
  ![(R₂ / R₁) * (sinLift (φ 1 - φ 0) - (δ / γ) * cosLift (φ 1 - φ 0)),
    (R₁ / R₂) * (sinLift (φ 0 - φ 1) - (d / c) * cosLift (φ 0 - φ 1)),
    (R₂ / R₁) * (sinLift (φ 1 - φ 2) - (δ / γ) * cosLift (φ 1 - φ 2))]

/-- First-order normal homological right-hand side $V_1(\phi)$. -/
@[expose] noncomputable def chainV1 (α γ a c : ℝ) (φ : Torus2Pi 3) :
    Vec ((∑ _ : Fin 3, 2) - 3) :=
  let R₁ := stuartLandauRadius α γ; let R₂ := stuartLandauRadius a c
  chainNormalVec ![(R₂ / γ) * cosLift (φ 1 - φ 0),
    (R₁ / c) * cosLift (φ 0 - φ 1), (R₂ / γ) * cosLift (φ 1 - φ 2)]

/-- First-order tangential gauge ${\bf g}_1(\phi)$ solving $\partial_\omega {\bf g}_1 = U_1$. -/
@[expose] noncomputable def chainG1 (α β γ δ a b c d : ℝ) (φ : Torus2Pi 3) : Vec 3 :=
  let R₁ := stuartLandauRadius α γ; let R₂ := stuartLandauRadius a c
  let ω₁ := stuartLandauFreq α β γ δ; let ω₂ := stuartLandauFreq a b c d
  (ω₁ - ω₂)⁻¹ • ![(R₂ / R₁) * (cosLift (φ 1 - φ 0) + (δ / γ) * sinLift (φ 1 - φ 0)),
    -(R₁ / R₂) * (cosLift (φ 0 - φ 1) + (d / c) * sinLift (φ 0 - φ 1)),
    (R₂ / R₁) * (cosLift (φ 1 - φ 2) + (δ / γ) * sinLift (φ 1 - φ 2))]

/-- First-order normal correction ${\bf h}_1(\phi)$ solving
$(\partial_\omega - L){\bf h}_1 = V_1$. -/
@[expose] noncomputable def chainH1 (α β γ δ a b c d : ℝ) (φ : Torus2Pi 3) :
    Vec ((∑ _ : Fin 3, 2) - 3) :=
  let R₁ := stuartLandauRadius α γ; let R₂ := stuartLandauRadius a c
  let ω₁ := stuartLandauFreq α β γ δ; let ω₂ := stuartLandauFreq a b c d
  let D₁ := 4 * α ^ 2 + (ω₁ - ω₂) ^ 2; let D₂ := 4 * a ^ 2 + (ω₁ - ω₂) ^ 2
  chainNormalVec ![(R₂ / (γ * D₁)) * (2 * α * cosLift (φ 1 - φ 0) +
      (ω₂ - ω₁) * sinLift (φ 1 - φ 0)),
    (R₁ / (c * D₂)) * (2 * a * cosLift (φ 0 - φ 1) + (ω₁ - ω₂) * sinLift (φ 0 - φ 1)),
    (R₂ / (γ * D₁)) * (2 * α * cosLift (φ 1 - φ 2) + (ω₂ - ω₁) * sinLift (φ 1 - φ 2))]

/-- First-order embedding correction $e_1(\phi) = e_0'(\phi){\bf g}_1(\phi) +
N(\phi){\bf h}_1(\phi)$. -/
@[expose] noncomputable def chainE1 (α β γ δ a b c d : ℝ) (φ : Torus2Pi 3) :
    Vec (∑ _ : Fin 3, 2) :=
  torusDeriv (chainE0 α γ a c) φ (chainG1 α β γ δ a b c d φ) +
    chainN γ δ c d φ (chainH1 α β γ δ a b c d φ)

private noncomputable def chainH1Vec (α β γ δ a b c d : ℝ) (φ : Torus2Pi 3) : Vec 3 :=
  let R₁ := stuartLandauRadius α γ; let R₂ := stuartLandauRadius a c
  let ω₁ := stuartLandauFreq α β γ δ; let ω₂ := stuartLandauFreq a b c d
  let D₁ := 4 * α ^ 2 + (ω₁ - ω₂) ^ 2; let D₂ := 4 * a ^ 2 + (ω₁ - ω₂) ^ 2
  ![(R₂ / (γ * D₁)) * (2 * α * cosLift (φ 1 - φ 0) + (ω₂ - ω₁) * sinLift (φ 1 - φ 0)),
    (R₁ / (c * D₂)) * (2 * a * cosLift (φ 0 - φ 1) + (ω₁ - ω₂) * sinLift (φ 0 - φ 1)),
    (R₂ / (γ * D₁)) * (2 * α * cosLift (φ 1 - φ 2) + (ω₂ - ω₁) * sinLift (φ 1 - φ 2))]

private theorem isSmoothOnTorus_chainH1Vec (α β γ δ a b c d : ℝ) :
    IsSmoothOnTorus (chainH1Vec α β γ δ a b c d) :=
  let h0 (k : ℝ) (i j : Fin 3) (a₁ b₁ : ℝ) := (trig3_sub 0 i j a₁ b₁).1.const_smul k
  isSmoothOnTorus_fin3 (h0 _ 1 0 _ _) (h0 _ 0 1 _ _) (h0 _ 1 2 _ _)

/-- Torus smoothness of the first-order tangential gauge `chainG1`. -/
theorem isSmoothOnTorus_chainG1 (α β γ δ a b c d : ℝ) :
    IsSmoothOnTorus (chainG1 α β γ δ a b c d) :=
  let h0 (c₁ c₂ b₁ : ℝ) (i j : Fin 3) : IsSmoothOnTorus (fun φ : Torus2Pi 3 ↦
      c₁ * (c₂ * (cosLift (φ i - φ j) + b₁ * sinLift (φ i - φ j)))) := by
    convert (trig3_sub 0 i j 1 b₁).1.const_smul (c₁ * c₂) using 2
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  isSmoothOnTorus_fin3 (h0 _ _ _ 1 0) (h0 _ _ _ 0 1) (h0 _ _ _ 1 2)

/-- Torus smoothness of the first-order normal correction `chainH1`. -/
theorem isSmoothOnTorus_chainH1 (α β γ δ a b c d : ℝ) :
    IsSmoothOnTorus (chainH1 α β γ δ a b c d) :=
  chainNormalCLM.contDiff.comp (isSmoothOnTorus_chainH1Vec α β γ δ a b c d)

/-- Torus smoothness of the first-order embedding correction `chainE1`. -/
theorem isSmoothOnTorus_chainE1 (α β γ δ a b c d : ℝ) :
    IsSmoothOnTorus (chainE1 α β γ δ a b c d) :=
  ((isSmoothOnTorus_chainE0 α γ a c).torusDeriv.clm_apply
    (isSmoothOnTorus_chainG1 α β γ δ a b c d)).add
    ((isSmoothOnTorus_chainN γ δ c d).clm_apply (isSmoothOnTorus_chainH1 α β γ δ a b c d))

/-- Explicit evaluation of the first-order tangential homological right-hand side $U_1$. -/
theorem chain_tangentialRHS1 {α β γ δ a b c d : ℝ}
    (hαγ : α * γ < 0) (hac : a * c < 0) (hω₁ : β * γ - α * δ ≠ 0) (hω₂ : b * c - a * d ≠ 0)
    (e_coeff : ℕ → Torus2Pi 3 → Vec (∑ _ : Fin 3, 2)) (f_coeff : ℕ → Torus2Pi 3 → Vec 3)
    (he₀ : e_coeff 0 = chainE0 α γ a c) :
    tangentialHomologicalRHS (chainE0 α γ a c) (chainN γ δ c d)
      (iterInhomogeneity (chainFCoeff α β γ δ a b c d) e_coeff f_coeff 1) =
      chainU1 α γ δ a c d := by
  funext φ; obtain ⟨x, rfl⟩ := surjective_torusCoe φ
  rw [tangentialHomologicalRHS_def, iterInhomogeneity_one _ e_coeff f_coeff he₀, chainFCoeff_one,
    ← chainProj_eq_torusObliqueProj hαγ hac, show chainProj γ δ c d (torusCoe x)
      (chainF1 (chainE0 α γ a c (torusCoe x))) = torusDeriv (chainE0 α γ a c) (torusCoe x)
      (chainU1 α γ δ a c d (torusCoe x)) by
    rw [chainF1_apply, chainE0_torusCoe, (flattenEquiv _).symm_apply_apply,
      chainProj_flatten_eq_torusDeriv_iff hαγ hac]
    simp only [vec3_eval2, chainU1, cosLift_torusCoe_sub, sinLift_torusCoe_sub, slProjCoord,
      Real.cos_sub, Real.sin_sub, cons_val_zero, cons_val_one]; exact ⟨by ring, by ring, by ring⟩,
    clmPinv_apply_self_of_injective
      (((chain_isNormallyHyperbolicWith hαγ hac hω₁ hω₂).1.2.2.2.2.1).injective_tangent
        (by decide) _)]

/-- Explicit evaluation of the first-order normal homological right-hand side $V_1$. -/
theorem chain_normalRHS1 {α β γ δ a b c d : ℝ}
    (hαγ : α * γ < 0) (hac : a * c < 0) (hω₁ : β * γ - α * δ ≠ 0) (hω₂ : b * c - a * d ≠ 0)
    (e_coeff : ℕ → Torus2Pi 3 → Vec (∑ _ : Fin 3, 2)) (f_coeff : ℕ → Torus2Pi 3 → Vec 3)
    (he₀ : e_coeff 0 = chainE0 α γ a c) :
    normalHomologicalRHS (chainE0 α γ a c) (chainN γ δ c d)
      (iterInhomogeneity (chainFCoeff α β γ δ a b c d) e_coeff f_coeff 1) =
      chainV1 α γ a c := by
  funext φ; obtain ⟨x, rfl⟩ := surjective_torusCoe φ
  rw [normalHomologicalRHS_def, iterInhomogeneity_one _ e_coeff f_coeff he₀, chainFCoeff_one,
    chainF1_apply, chainE0_torusCoe, (flattenEquiv (fun _ : Fin 3 ↦ 2)).symm_apply_apply]
  refine chainNormalRHS_flatten hαγ hac hω₁ hω₂ x _ _ ?_ ?_ ?_ <;>
    simp only [vec3_eval2, cons_val_zero, cons_val_one, rot2CLM_apply, Real.cos_neg, Real.sin_neg,
      Real.cos_sub, cosLift_torusCoe_sub] <;> ring

/-- Solution of the first tangential homological equation $\partial_\omega {\bf g}_1 = U_1$ with
${\bf f}_1 = 0$ when $\omega_1 \neq \omega_2$. -/
theorem torusDirDeriv_chainG1 {α β γ δ a b c d : ℝ}
    (hΔω : stuartLandauFreq α β γ δ ≠ stuartLandauFreq a b c d) :
    torusDirDeriv (chainOmega α β γ δ a b c d) (chainG1 α β γ δ a b c d) =
      chainU1 α γ δ a c d := by
  have hG := isSmoothOnTorus_chainG1 α β γ δ a b c d; have hωne := sub_ne_zero.2 hΔω
  funext φ; refine vec3_eq ?_ ?_ ?_ <;> rw [torusDirDeriv_pi_apply _ hG φ]
  · simp only [chainG1, Pi.smul_apply, smul_eq_mul, vec3_eval0, mul_add, ← mul_assoc,
      congrFun (trig3_sub _ 1 0 _ _).2 φ, chainOmega_eq, vec3_eval1, chainU1]
    field_simp [hωne]; ring
  · simp only [chainG1, Pi.smul_apply, smul_eq_mul, vec3_eval1, mul_add, ← mul_assoc,
      congrFun (trig3_sub _ 0 1 _ _).2 φ, chainOmega_eq, vec3_eval0, chainU1]
    field_simp [hωne]; ring
  · simp only [chainG1, Pi.smul_apply, smul_eq_mul, vec3_eval2, mul_add, ← mul_assoc,
      congrFun (trig3_sub _ 1 2 _ _).2 φ, chainOmega_eq, vec3_eval1, chainU1]
    field_simp [hωne]; ring

/-- Solution of the first normal homological equation
$(\partial_\omega - L){\bf h}_1(\phi) = V_1(\phi)$. -/
theorem chainH1_homological {α β γ δ a b c d : ℝ}
    (hαγ : α * γ < 0) (hac : a * c < 0) (φ : Torus2Pi 3) :
    torusDirDeriv (chainOmega α β γ δ a b c d) (chainH1 α β γ δ a b c d) φ -
      chainL α a (chainH1 α β γ δ a b c d φ) = chainV1 α γ a c φ := by
  have hHv := isSmoothOnTorus_chainH1Vec α β γ δ a b c d
  have hD₁ : 4 * α ^ 2 + (stuartLandauFreq α β γ δ - stuartLandauFreq a b c d) ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (by positivity [left_ne_zero_of_mul hαγ.ne]) (sq_nonneg _)).ne'
  have hD₂ : 4 * a ^ 2 + (stuartLandauFreq α β γ δ - stuartLandauFreq a b c d) ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (by positivity [left_ne_zero_of_mul hac.ne]) (sq_nonneg _)).ne'
  have hclm : ∀ v, chainNormalCLM v = chainNormalVec v := fun _ ↦ rfl
  rw [show chainH1 α β γ δ a b c d = fun ψ ↦ chainNormalCLM (chainH1Vec α β γ δ a b c d ψ) from rfl,
    torusDirDeriv_clm_comp _ chainNormalCLM (hHv.differentiable (by simp))]
  dsimp only; rw [hclm, hclm, chainL_chainNormalVec, ← hclm, ← hclm, ← map_sub, hclm]
  refine congrArg chainNormalVec (vec3_eq ?_ ?_ ?_) <;>
    rw [Pi.sub_apply, torusDirDeriv_pi_apply _ hHv φ]
  · simp only [chainH1Vec, vec3_eval0, chainAlpha_apply, mul_add, ← mul_assoc,
      congrFun (trig3_sub _ 1 0 _ _).2 φ, chainOmega_eq, vec3_eval1]; field_simp [hD₁]; ring
  · simp only [chainH1Vec, vec3_eval1, chainAlpha_apply, mul_add, ← mul_assoc,
      congrFun (trig3_sub _ 0 1 _ _).2 φ, chainOmega_eq, vec3_eval0]; field_simp [hD₂]; ring
  · simp only [chainH1Vec, vec3_eval2, chainAlpha_apply, mul_add, ← mul_assoc,
      congrFun (trig3_sub _ 1 2 _ _).2 φ, chainOmega_eq, vec3_eval1]; field_simp [hD₁]; ring

/-- First-order linearized conjugacy equation $\mathfrak{c}(e_1, 0) = {\bf G}_1$ for the
3-oscillator Stuart–Landau chain. -/
theorem chain_linearizedConjugacyOp1 {α β γ δ a b c d : ℝ}
    (hαγ : α * γ < 0) (hac : a * c < 0) (hω₁ : β * γ - α * δ ≠ 0) (hω₂ : b * c - a * d ≠ 0)
    (hΔω : stuartLandauFreq α β γ δ ≠ stuartLandauFreq a b c d)
    (e_coeff : ℕ → Torus2Pi 3 → Vec (∑ _ : Fin 3, 2)) (f_coeff : ℕ → Torus2Pi 3 → Vec 3)
    (he₀ : e_coeff 0 = chainE0 α γ a c) :
    linearizedConjugacyOp (chainF0 α β γ δ a b c d) (chainE0 α γ a c)
      (chainOmega α β γ δ a b c d) (chainE1 α β γ δ a b c d) 0 =
      iterInhomogeneity (chainFCoeff α β γ δ a b c d) e_coeff f_coeff 1 := by
  obtain ⟨_, hemb, hconj, hN, htrans, hflow⟩ :=
    (chain_isNormallyHyperbolicWith hαγ hac hω₁ hω₂).1
  have hF0 : Differentiable ℝ (chainF0 α β γ δ a b c d) :=
    (stuartLandauProductField_contDiff _ _ _ _).differentiable (by simp)
  funext φ; rw [show chainE1 α β γ δ a b c d = fun ψ ↦ torusDeriv (chainE0 α γ a c) ψ
      (chainG1 α β γ δ a b c d ψ) + chainN γ δ c d ψ (chainH1 α β γ δ a b c d ψ) from rfl,
    linearizedConjugacyOp_eq_iff_homological (by decide : 3 ≤ ∑ _ : Fin 3, 2)
      (hemb.1.of_le (by simp)) hF0 hconj (hN.differentiable (by simp)) htrans
      ((variationalparametrisation hemb.1 hconj hN).1 hflow)
      ((isSmoothOnTorus_chainG1 α β γ δ a b c d).differentiable (by simp))
      ((isSmoothOnTorus_chainH1 α β γ δ a b c d).differentiable (by simp)) 0 _ φ]
  refine ⟨by simpa only [Pi.zero_apply, add_zero, congrFun (chain_tangentialRHS1 hαγ hac hω₁ hω₂
      e_coeff f_coeff he₀) φ] using congrFun (torusDirDeriv_chainG1 hΔω) φ,
    by rw [congrFun (chain_normalRHS1 hαγ hac hω₁ hω₂ e_coeff f_coeff he₀) φ]
       exact chainH1_homological hαγ hac φ⟩

/-! ### 5. Second-order decomposition and projected equations -/

/-- Effective phase-coupling constant $A$ governing remote synchronisation in the 3-oscillator
Stuart–Landau chain. -/
@[expose] def chainA (α β γ δ a b c d : ℝ) : ℝ :=
  let ω₁ := stuartLandauFreq α β γ δ; let ω₂ := stuartLandauFreq a b c d
  ((δ / γ) * (ω₂ - ω₁) + a * (1 + (d * δ) / (c * γ)) +
    2 * a ^ 2 * (d / c + δ / γ) / (ω₂ - ω₁)) / (4 * a ^ 2 + (ω₁ - ω₂) ^ 2)

/-- Effective phase-coupling constant $B$ in the second-order reduced phase dynamics of the
3-oscillator Stuart–Landau chain. -/
@[expose] def chainB (α β γ δ a b c d : ℝ) : ℝ :=
  let ω₁ := stuartLandauFreq α β γ δ; let ω₂ := stuartLandauFreq a b c d
  ((ω₂ - ω₁) + a * (d / c - δ / γ) +
    2 * a ^ 2 * (1 - (d * δ) / (c * γ)) / (ω₂ - ω₁)) / (4 * a ^ 2 + (ω₁ - ω₂) ^ 2)

/-- Normal component $T_1(\phi) \in \mathrm{im}\, N(\phi)$ of $\frac{1}{2}({\bf F}_0'' \circ e_0)
(e_1, e_1)$. -/
@[expose] noncomputable def chainT1 (α β γ δ a b c d : ℝ) (φ : Torus2Pi 3) :
    Vec (∑ _ : Fin 3, 2) :=
  let v := (flattenEquiv (fun _ : Fin 3 ↦ 2)).symm (chainE1 α β γ δ a b c d φ)
  flattenEquiv (fun _ : Fin 3 ↦ 2) fun j ↦
    let R := stuartLandauRadius (chainAlpha α a j) (chainGamma γ c j)
    (2 * R * (v j 0 ^ 2 + v j 1 ^ 2)) •
      rotTorus (fun _ ↦ φ j) ![chainGamma γ c j, chainDelta δ d j]

/-- Remaining second-order quadratic term $T_2(\phi)$ of $\frac{1}{2}({\bf F}_0'' \circ e_0)
(e_1, e_1)$. -/
@[expose] noncomputable def chainT2 (α β γ δ a b c d : ℝ) (φ : Torus2Pi 3) :
    Vec (∑ _ : Fin 3, 2) :=
  let v := (flattenEquiv (fun _ : Fin 3 ↦ 2)).symm (chainE1 α β γ δ a b c d φ)
  flattenEquiv (fun _ : Fin 3 ↦ 2) fun j ↦
    let R := stuartLandauRadius (chainAlpha α a j) (chainGamma γ c j)
    let w := rotTorus (fun _ ↦ -φ j) ![v j 0 ^ 2 - v j 1 ^ 2, 2 * v j 0 * v j 1]
    R • ![chainGamma γ c j * w 0 - chainDelta δ d j * w 1,
      chainGamma γ c j * w 1 + chainDelta δ d j * w 0]

private theorem sndFDeriv_eq_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ 2 f) (x v w : E) :
    fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v :=
  (DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp x
    ((((contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := 1)).1 hf).2.2.differentiable
      one_ne_zero) x).hasFDerivAt).fderiv v).symm

private theorem fderiv_vec2_apply {f₀ f₁ : Vec 2 → ℝ} {d₀ d₁ : Vec 2 →L[ℝ] ℝ} {x : Vec 2}
    (h₀ : HasFDerivAt f₀ d₀ x) (h₁ : HasFDerivAt f₁ d₁ x) (v : Vec 2) :
    fderiv ℝ (fun y ↦ ![f₀ y, f₁ y]) x v = ![d₀ v, d₁ v] := by
  have h : HasFDerivAt (fun y ↦ ![f₀ y, f₁ y]) (ContinuousLinearMap.pi ![d₀, d₁]) x :=
    hasFDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
  rw [h.fderiv]; exact vec2_eq rfl rfl

private theorem stuartLandauField_sndFDeriv (α β γ δ : ℝ) (x v : Vec 2) :
    (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (stuartLandauField α β γ δ)) x v v =
      ![(v 0 ^ 2 + v 1 ^ 2) * (γ * x 0 - δ * x 1) +
          2 * (x 0 * v 0 + x 1 * v 1) * (γ * v 0 - δ * v 1),
        (v 0 ^ 2 + v 1 ^ 2) * (δ * x 0 + γ * x 1) +
          2 * (x 0 * v 0 + x 1 * v 1) * (δ * v 0 + γ * v 1)] := by
  let p0 : Vec 2 →L[ℝ] ℝ := proj 0; let p1 : Vec 2 →L[ℝ] ℝ := proj 1
  have hr2 (y : Vec 2) :=
    ((p0.hasFDerivAt (x := y)).pow 2).fun_add ((p1.hasFDerivAt (x := y)).pow 2)
  have hfd (y : Vec 2) : fderiv ℝ (stuartLandauField α β γ δ) y v =
      ![α * v 0 - β * v 1 + (p0 y ^ 2 + p1 y ^ 2) * (γ * v 0 - δ * v 1) +
          2 * (p0 y * v 0 + p1 y * v 1) * (γ * p0 y - δ * p1 y),
        β * v 0 + α * v 1 + (p0 y ^ 2 + p1 y ^ 2) * (δ * v 0 + γ * v 1) +
          2 * (p0 y * v 0 + p1 y * v 1) * (δ * p0 y + γ * p1 y)] := by
    have hf0 : HasFDerivAt (fun z : Vec 2 ↦ stuartLandauField α β γ δ z 0) _ y :=
      ((p0.hasFDerivAt.const_mul α).fun_sub (p1.hasFDerivAt.const_mul β)).fun_add
        ((hr2 y).fun_mul ((p0.hasFDerivAt.const_mul γ).fun_sub (p1.hasFDerivAt.const_mul δ)))
    have hf1 : HasFDerivAt (fun z : Vec 2 ↦ stuartLandauField α β γ δ z 1) _ y :=
      ((p0.hasFDerivAt.const_mul β).fun_add (p1.hasFDerivAt.const_mul α)).fun_add
        ((hr2 y).fun_mul ((p0.hasFDerivAt.const_mul δ).fun_add (p1.hasFDerivAt.const_mul γ)))
    rw [show stuartLandauField α β γ δ = fun z ↦ ![stuartLandauField α β γ δ z 0,
      stuartLandauField α β γ δ z 1] from funext fun _ ↦ vec2_eq rfl rfl,
      fderiv_vec2_apply hf0 hf1]
    refine vec2_eq ?_ ?_ <;> simp only [add_apply, sub_apply, smul_apply, p0, p1, proj_apply,
      smul_eq_mul, cons_val_zero, cons_val_one] <;> ring
  have hdot := (((p0.hasFDerivAt (x := x)).mul_const (v 0)).fun_add
    ((p1.hasFDerivAt (x := x)).mul_const (v 1))).const_mul 2
  have hg0 := ((hasFDerivAt_const (α * v 0 - β * v 1) x).fun_add ((hr2 x).fun_mul
    (hasFDerivAt_const (γ * v 0 - δ * v 1) x))).fun_add
    (hdot.fun_mul ((p0.hasFDerivAt.const_mul γ).fun_sub (p1.hasFDerivAt.const_mul δ)))
  have hg1 := ((hasFDerivAt_const (β * v 0 + α * v 1) x).fun_add ((hr2 x).fun_mul
    (hasFDerivAt_const (δ * v 0 + γ * v 1) x))).fun_add
    (hdot.fun_mul ((p0.hasFDerivAt.const_mul δ).fun_add (p1.hasFDerivAt.const_mul γ)))
  rw [sndFDeriv_eq_apply ((stuartLandauField_contDiff α β γ δ).of_le (WithTop.coe_le_coe.2 le_top)),
    show (fun y ↦ fderiv ℝ (stuartLandauField α β γ δ) y v) = _ from funext hfd,
    fderiv_vec2_apply hg0 hg1]
  refine vec2_eq ?_ ?_ <;> simp only [Pi.smul_apply, smul_eq_mul, add_apply, sub_apply, smul_apply,
    zero_apply, p0, p1, proj_apply, cons_val_zero, cons_val_one] <;> ring

private theorem fderiv_fderiv_uncoupledProductVectorField {m : ℕ} (d : Fin m → ℕ)
    {F : (j : Fin m) → Vec (d j) → Vec (d j)} (hF : ∀ j, ContDiff ℝ 2 (F j))
    (x v w : Vec (∑ j, d j)) : fderiv ℝ (fderiv ℝ (uncoupledProductVectorField d F)) x v w =
      flattenEquiv d (fun j ↦ fderiv ℝ (fderiv ℝ (F j)) ((flattenEquiv d).symm x j)
        ((flattenEquiv d).symm v j) ((flattenEquiv d).symm w j)) := by
  let p (j : Fin m) := (proj j).comp (flattenEquiv d).symm.toContinuousLinearMap
  have hp_fd : HasFDerivAt (fun y j ↦ fderiv ℝ (F j) (p j y) ((flattenEquiv d).symm w j)) _ x :=
    hasFDerivAt_pi.2 fun j ↦ ((ContinuousLinearMap.apply ℝ (Vec (d j))
      ((flattenEquiv d).symm w j)).hasFDerivAt.comp (p j x) ((((contDiff_succ_iff_fderiv
      (𝕜 := ℝ) (n := 1)).1 (hF j)).2.2.differentiable one_ne_zero) (p j x)).hasFDerivAt).comp
      x (p j).hasFDerivAt
  rw [sndFDeriv_eq_apply (contDiff_uncoupledProductVectorField d hF),
    show (fun y ↦ fderiv ℝ (uncoupledProductVectorField d F) y w) = ⇑(flattenEquiv d) ∘ fun y j ↦
      fderiv ℝ (F j) (p j y) ((flattenEquiv d).symm w j) from funext fun _ ↦
        fderiv_uncoupledProductVectorField d (fun j ↦ (hF j).differentiable (by simp) _) w,
    ((flattenEquiv d).hasFDerivAt.comp x hp_fd).fderiv]; rfl

/-- Decomposition $\frac{1}{2}({\bf F}_0'' \circ e_0)(e_1, e_1) = T_1 + T_2$ for the
3-oscillator Stuart–Landau chain. -/
theorem chain_d2F0_eq (α β γ δ a b c d : ℝ) (φ : Torus2Pi 3) :
    (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (chainF0 α β γ δ a b c d)) (chainE0 α γ a c φ)
      (chainE1 α β γ δ a b c d φ) (chainE1 α β γ δ a b c d φ) =
      chainT1 α β γ δ a b c d φ + chainT2 α β γ δ a b c d φ := by
  obtain ⟨x, rfl⟩ := surjective_torusCoe φ
  rw [chainF0, chainE0, stuartLandauProductField_def, fderiv_fderiv_uncoupledProductVectorField _
      (fun _ ↦ (stuartLandauField_contDiff _ _ _ _).of_le (WithTop.coe_le_coe.2 le_top)),
    ← map_smul, chainT1, chainT2, ← map_add, stuartLandauProductEmbedding_torusCoe,
    (flattenEquiv (fun _ : Fin 3 ↦ 2)).symm_apply_apply]
  refine congrArg (flattenEquiv (fun _ : Fin 3 ↦ 2)) (funext fun j ↦ ?_)
  rw [Pi.smul_apply, stuartLandauField_sndFDeriv]
  simp only [Pi.add_apply, show ∀ j : Fin 3, (fun _ : Fin 1 ↦ torusCoe x j) =
      torusCoe (fun _ ↦ x j) from fun _ ↦ rfl, show ∀ j : Fin 3, (fun _ : Fin 1 ↦ -torusCoe x j)
      = torusCoe (fun _ ↦ -x j) from fun _ ↦ rfl, rotTorus_torusCoe, rot2CLM_apply, Real.cos_neg,
    Real.sin_neg, cons_val_zero, cons_val_one]
  refine vec2_eq ?_ ?_ <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one] <;> ring

/-- Representation of $T_1(\phi)$ in the image of the normal framing $N(\phi)$. -/
theorem chainT1_eq_chainN (α β γ δ a b c d : ℝ) (φ : Torus2Pi 3) :
    chainT1 α β γ δ a b c d φ = chainN γ δ c d φ (chainNormalVec fun j ↦
      2 * stuartLandauRadius (chainAlpha α a j) (chainGamma γ c j) *
        (((flattenEquiv (fun _ : Fin 3 ↦ 2)).symm (chainE1 α β γ δ a b c d φ) j 0) ^ 2 +
          ((flattenEquiv (fun _ : Fin 3 ↦ 2)).symm (chainE1 α β γ δ a b c d φ) j 1) ^ 2)) := by
  obtain ⟨x, rfl⟩ := surjective_torusCoe φ; rw [chainT1, chainN_chainNormalVec]
  exact congrArg (flattenEquiv (fun _ : Fin 3 ↦ 2)) (funext fun j ↦ by
    rw [show (fun _ : Fin 1 ↦ torusCoe x j) = torusCoe (fun _ ↦ x j) from rfl,
      stuartLandauNormalFrame_torusCoe, rotTorus_torusCoe])

/-- Annihilation of $T_1(\phi)$ by the tangential oblique projection $\pi(\phi)$. -/
theorem chainProj_chainT1 {α β γ δ a b c d : ℝ} (hγ : γ ≠ 0) (hc : c ≠ 0) (φ : Torus2Pi 3) :
    chainProj γ δ c d φ (chainT1 α β γ δ a b c d φ) = 0 := by
  rw [chainT1, chainProj, stuartLandauProductProj_apply,
    (flattenEquiv (fun _ : Fin 3 ↦ 2)).symm_apply_apply, ← map_zero (flattenEquiv _)]
  exact congrArg (flattenEquiv _) (funext fun j ↦ by
    rw [map_smul, stuartLandauProj_normal _ _ (by fin_cases j <;> [exact hγ; exact hc; exact hγ]),
      smul_zero]; rfl)

/-- Constant term $C$ in $U_2^{1\mathrm{st}}$. -/
@[expose] def chainC (α β γ δ a b c d : ℝ) : ℝ :=
  let Δω := stuartLandauFreq α β γ δ - stuartLandauFreq a b c d; let D₁ := 4 * α ^ 2 + Δω ^ 2
  ((γ ^ 2 + δ ^ 2) / γ) * (-a / c) * ((2 * α / D₁) * (2 * α * δ / (γ * D₁) + 1 / Δω) +
    (-Δω / D₁) * (-δ * Δω / (γ * D₁) + δ / (γ * Δω)))
/-- Coefficient $D$ of $\sin(2\phi_2 - 2\phi_1)$ in $U_2^{1\mathrm{st}}$. -/
@[expose] def chainD (α β γ δ a b c d : ℝ) : ℝ :=
  let Δω := stuartLandauFreq α β γ δ - stuartLandauFreq a b c d; let D₁ := 4 * α ^ 2 + Δω ^ 2
  ((γ ^ 2 + δ ^ 2) / γ) * (-a / c) * ((2 * α / D₁) * (-δ * Δω / (γ * D₁) + δ / (γ * Δω)) +
    (-Δω / D₁) * (2 * α * δ / (γ * D₁) + 1 / Δω))
/-- Coefficient $E$ of $\cos(2\phi_2 - 2\phi_1)$ in $U_2^{1\mathrm{st}}$. -/
@[expose] def chainE (α β γ δ a b c d : ℝ) : ℝ :=
  let Δω := stuartLandauFreq α β γ δ - stuartLandauFreq a b c d; let D₁ := 4 * α ^ 2 + Δω ^ 2
  ((γ ^ 2 + δ ^ 2) / γ) * (-a / c) * ((2 * α / D₁) * (2 * α * δ / (γ * D₁) + 1 / Δω) -
    (-Δω / D₁) * (-δ * Δω / (γ * D₁) + δ / (γ * Δω)))
/-- Constant term $\tilde C$ in the second component of $U_2^{1\mathrm{st}}$. -/
@[expose] def chainCTilde (α β γ δ a b c d : ℝ) : ℝ :=
  let Δω := stuartLandauFreq α β γ δ - stuartLandauFreq a b c d; let D₂ := 4 * a ^ 2 + Δω ^ 2
  ((c ^ 2 + d ^ 2) / c) * (-α / γ) * ((2 * a / D₂) * (2 * a * d / (c * D₂) - 1 / Δω) +
    (Δω / D₂) * (d * Δω / (c * D₂) - d / (c * Δω)))
/-- Coefficient $\tilde D$ of $\sin(2\phi_2 - 2\phi_1)$ in $U_2^{1\mathrm{st}}$. -/
@[expose] def chainDTilde (α β γ δ a b c d : ℝ) : ℝ :=
  let Δω := stuartLandauFreq α β γ δ - stuartLandauFreq a b c d; let D₂ := 4 * a ^ 2 + Δω ^ 2
  (-((c ^ 2 + d ^ 2) / c) * (-α / γ) * ((2 * a / D₂) * (d * Δω / (c * D₂) - d / (c * Δω)) +
    (Δω / D₂) * (2 * a * d / (c * D₂) - 1 / Δω)))
/-- Coefficient $\tilde E$ of $\cos(2\phi_2 - 2\phi_1)$ in $U_2^{1\mathrm{st}}$. -/
@[expose] def chainETilde (α β γ δ a b c d : ℝ) : ℝ :=
  let Δω := stuartLandauFreq α β γ δ - stuartLandauFreq a b c d; let D₂ := 4 * a ^ 2 + Δω ^ 2
  ((c ^ 2 + d ^ 2) / c) * (-α / γ) * ((2 * a / D₂) * (2 * a * d / (c * D₂) - 1 / Δω) -
    (Δω / D₂) * (d * Δω / (c * D₂) - d / (c * Δω)))

/-- First part $U_2^{1\mathrm{st}}(\phi) = (e_0'(\phi))^+ \pi(\phi) T_2(\phi)$ of $U_2$. -/
@[expose] noncomputable def chainU2First (α β γ δ a b c d : ℝ) (φ : Torus2Pi 3) : Vec 3 :=
  let C := chainC α β γ δ a b c d; let D := chainD α β γ δ a b c d
  let E := chainE α β γ δ a b c d; let C' := chainCTilde α β γ δ a b c d
  let D' := chainDTilde α β γ δ a b c d; let E' := chainETilde α β γ δ a b c d
  ![C + D * sinLift (2 • (φ 1 - φ 0)) + E * cosLift (2 • (φ 1 - φ 0)),
    C' + D' * sinLift (2 • (φ 1 - φ 0)) + E' * cosLift (2 • (φ 1 - φ 0)),
    C + D * sinLift (2 • (φ 1 - φ 2)) + E * cosLift (2 • (φ 1 - φ 2))]

/-- Constant term $\tilde B$ in the second component of $U_2^{2\mathrm{nd}}$. -/
@[expose] def chainBTilde (α β γ δ a b c d : ℝ) : ℝ :=
  let Δω := stuartLandauFreq α β γ δ - stuartLandauFreq a b c d; let D₁ := 4 * α ^ 2 + Δω ^ 2
  (((2 * α * δ / (γ * D₁) + 1 / Δω) - (-Δω / D₁)) -
    (d / c) * ((2 * α / D₁) + (-δ * Δω / (γ * D₁) + δ / (γ * Δω)))) / 2
/-- Coefficient $F$ in the first and third components of $U_2^{2\mathrm{nd}}$. -/
@[expose] def chainF (α β γ δ a b c d : ℝ) : ℝ :=
  let Δω := stuartLandauFreq α β γ δ - stuartLandauFreq a b c d; let D₂ := 4 * a ^ 2 + Δω ^ 2
  (-(((2 * a / D₂) - (d * Δω / (c * D₂) - d / (c * Δω))) +
    (δ / γ) * ((2 * a * d / (c * D₂) - 1 / Δω) + (Δω / D₂))) / 2)
/-- Coefficient $G$ in the first and third components of $U_2^{2\mathrm{nd}}$. -/
@[expose] def chainG (α β γ δ a b c d : ℝ) : ℝ :=
  let Δω := stuartLandauFreq α β γ δ - stuartLandauFreq a b c d; let D₂ := 4 * a ^ 2 + Δω ^ 2
  (((2 * a * d / (c * D₂) - 1 / Δω) + (Δω / D₂)) -
    (δ / γ) * ((2 * a / D₂) - (d * Δω / (c * D₂) - d / (c * Δω)))) / 2
/-- Coefficient $\tilde F$ in the second component of $U_2^{2\mathrm{nd}}$. -/
@[expose] def chainFTilde (α β γ δ a b c d : ℝ) : ℝ :=
  let Δω := stuartLandauFreq α β γ δ - stuartLandauFreq a b c d; let D₁ := 4 * α ^ 2 + Δω ^ 2
  (((2 * α / D₁) - (-δ * Δω / (γ * D₁) + δ / (γ * Δω))) +
    (d / c) * ((2 * α * δ / (γ * D₁) + 1 / Δω) + (-Δω / D₁))) / 2
/-- Coefficient $\tilde G$ in the second component of $U_2^{2\mathrm{nd}}$. -/
@[expose] def chainGTilde (α β γ δ a b c d : ℝ) : ℝ :=
  let Δω := stuartLandauFreq α β γ δ - stuartLandauFreq a b c d; let D₁ := 4 * α ^ 2 + Δω ^ 2
  (((2 * α * δ / (γ * D₁) + 1 / Δω) + (-Δω / D₁)) -
    (d / c) * ((2 * α / D₁) - (-δ * Δω / (γ * D₁) + δ / (γ * Δω)))) / 2

/-- Second part $U_2^{2\mathrm{nd}}(\phi) = (e_0'(\phi))^+ \pi(\phi) {\bf F}_1'(e_0(\phi))
e_1(\phi)$ of $U_2$. -/
@[expose] noncomputable def chainU2Second (α β γ δ a b c d : ℝ) (φ : Torus2Pi 3) : Vec 3 :=
  let A := chainA α β γ δ a b c d; let B := chainB α β γ δ a b c d
  let B' := chainBTilde α β γ δ a b c d; let F := chainF α β γ δ a b c d
  let G := chainG α β γ δ a b c d; let F' := chainFTilde α β γ δ a b c d
  let G' := chainGTilde α β γ δ a b c d
  ![B + F * sinLift (2 • (φ 0 - φ 1)) + G * cosLift (2 • (φ 0 - φ 1)),
    B' + F' * sinLift (2 • (φ 0 - φ 1)) + G' * cosLift (2 • (φ 0 - φ 1)),
    A * sinLift (φ 0 - φ 2) + B * cosLift (φ 0 - φ 2) +
      F * sinLift (φ 0 + φ 2 - 2 • φ 1) + G * cosLift (φ 0 + φ 2 - 2 • φ 1)]

private theorem chainE1_torusCoe (α β γ δ a b c d : ℝ) (x : Vec 3) :
    chainE1 α β γ δ a b c d (torusCoe x) = flattenEquiv (fun _ : Fin 3 ↦ 2) fun j ↦
      rot2CLM (x j) ![chainGamma γ c j * chainH1Vec α β γ δ a b c d (torusCoe x) j,
        stuartLandauRadius (chainAlpha α a j) (chainGamma γ c j) *
          chainG1 α β γ δ a b c d (torusCoe x) j +
        chainDelta δ d j * chainH1Vec α β γ δ a b c d (torusCoe x) j] := by
  rw [chainE1, chainE0, stuartLandauProductEmbedding_def, mProductEmbedding_torusDeriv _ (fun j ↦
      (stuartLandau_isSmoothOnTorus_embedding _ _).differentiable (by simp)),
    show chainH1 α β γ δ a b c d (torusCoe x) = chainNormalVec
      (chainH1Vec α β γ δ a b c d (torusCoe x)) from rfl, chainN_chainNormalVec, ← map_add]
  refine congrArg (flattenEquiv (fun _ : Fin 3 ↦ 2)) (funext fun j ↦ ?_)
  change torusDeriv _ (fun _ ↦ torusCoe x j) _ + stuartLandauNormalFrame _ _ _ _ = _
  rw [show (fun _ : Fin 1 ↦ torusCoe x j) = torusCoe (fun _ ↦ x j) from rfl,
    stuartLandauEmbedding_torusDeriv, stuartLandauNormalFrame_torusCoe, rotTorus_torusCoe,
    ← map_smul, ← map_smul, ← map_add]
  exact congrArg (rot2CLM (x j)) (vec2_eq
    (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val_zero]; ring)
    (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val_one, cons_val_zero]; ring))

private theorem sl_T2_coord {γ δ R₁ R₂ p q r s θx θ : ℝ} (hγ : γ ≠ 0) (hR₁ : R₁ ≠ 0) :
    let z := rot2CLM θx ![R₂ * (p * Real.cos θ + q * Real.sin θ),
      R₂ * (r * Real.cos θ + s * Real.sin θ)]
    let w := rot2CLM (-θx) ![z 0 ^ 2 - z 1 ^ 2, 2 * z 0 * z 1]
    slProjCoord γ δ R₁ θx (R₁ • ![γ * w 0 - δ * w 1, γ * w 1 + δ * w 0]) =
      ((γ ^ 2 + δ ^ 2) / γ) * R₂ ^ 2 * (p * r + q * s) +
        ((γ ^ 2 + δ ^ 2) / γ) * R₂ ^ 2 * (p * s + q * r) * Real.sin (2 * θ) +
        ((γ ^ 2 + δ ^ 2) / γ) * R₂ ^ 2 * (p * r - q * s) * Real.cos (2 * θ) := by
  intro z w
  have hw : Real.cos θx * w 1 - Real.sin θx * w 0 =
      2 * (R₂ * (p * Real.cos θ + q * Real.sin θ)) * (R₂ * (r * Real.cos θ + s * Real.sin θ)) := by
    simp only [w, z, rot2CLM_apply, Real.cos_neg, Real.sin_neg, cons_val_zero, cons_val_one]
    linear_combination 2 * (R₂ * (p * Real.cos θ + q * Real.sin θ)) *
      (R₂ * (r * Real.cos θ + s * Real.sin θ)) *
      (Real.cos θx ^ 2 + Real.sin θx ^ 2 + 1) * Real.cos_sq_add_sin_sq θx
  have hsl : slProjCoord γ δ R₁ θx (R₁ • ![γ * w 0 - δ * w 1, γ * w 1 + δ * w 0]) =
      ((γ ^ 2 + δ ^ 2) / γ) * (Real.cos θx * w 1 - Real.sin θx * w 0) := by
    simp only [slProjCoord, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one]
    field_simp [hγ, hR₁]; ring
  rw [hsl, hw, show 2 * θ = θ + θ from two_mul θ, Real.sin_add, Real.cos_add]
  linear_combination ((γ ^ 2 + δ ^ 2) / γ) * R₂ ^ 2 * (p * r + q * s) * Real.cos_sq_add_sin_sq θ

private theorem slProj_DF1_helper {γ δ p q r s θ ψ : ℝ} (hγ : γ ≠ 0) :
    (((r * Real.cos θ + s * Real.sin θ) - (δ / γ) * (p * Real.cos θ + q * Real.sin θ)) *
        Real.cos ψ +
      ((p * Real.cos θ + q * Real.sin θ) + (δ / γ) * (r * Real.cos θ + s * Real.sin θ)) *
        Real.sin ψ) =
      (((p + s) + (δ / γ) * (r - q)) / 2) * Real.sin (ψ + θ) +
        (((r - q) - (δ / γ) * (p + s)) / 2) * Real.cos (ψ + θ) +
        (-((p - s) + (δ / γ) * (r + q)) / 2) * Real.sin (θ - ψ) +
        (((r + q) - (δ / γ) * (p - s)) / 2) * Real.cos (θ - ψ) := by
  rw [Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub]; field_simp [hγ]; ring

private theorem chainAB_eq {α β γ δ a b c d : ℝ} (hp : IsDetunedChain α β γ δ a b c d) :
    let Δω := stuartLandauFreq α β γ δ - stuartLandauFreq a b c d; let D₂ := 4 * a ^ 2 + Δω ^ 2
    chainA α β γ δ a b c d = (((2 * a / D₂) + (d * Δω / (c * D₂) - d / (c * Δω))) +
      (δ / γ) * ((2 * a * d / (c * D₂) - 1 / Δω) - (Δω / D₂))) / 2 ∧
    chainB α β γ δ a b c d = (((2 * a * d / (c * D₂) - 1 / Δω) - (Δω / D₂)) -
      (δ / γ) * ((2 * a / D₂) + (d * Δω / (c * D₂) - d / (c * Δω)))) / 2 := by
  intro Δω D₂; have hΔ := hp.freq_sub_ne; have hD₂ := hp.denom2_ne
  simp only [chainA, chainB]; dsimp only [D₂, Δω]
  rw [show stuartLandauFreq a b c d - stuartLandauFreq α β γ δ =
    -(stuartLandauFreq α β γ δ - stuartLandauFreq a b c d) by ring]
  generalize stuartLandauFreq α β γ δ - stuartLandauFreq a b c d = Δ at hΔ hD₂ ⊢
  constructor <;> · field_simp [hp.gamma_ne, hp.c_ne, hΔ, hD₂]; ring

private theorem e1_comp0_eq {α β γ δ a b c d : ℝ} (hp : IsDetunedChain α β γ δ a b c d)
    (x : Vec 3) (j : Fin 3) (hj : j = 0 ∨ j = 2) :
    let Δω := stuartLandauFreq α β γ δ - stuartLandauFreq a b c d; let D₁ := 4 * α ^ 2 + Δω ^ 2
    (flattenEquiv (fun _ : Fin 3 ↦ 2)).symm (chainE1 α β γ δ a b c d (torusCoe x)) j =
      rot2CLM (x j) ![stuartLandauRadius a c * ((2 * α / D₁) * Real.cos (x 1 - x j) +
          (-Δω / D₁) * Real.sin (x 1 - x j)),
        stuartLandauRadius a c * ((2 * α * δ / (γ * D₁) + 1 / Δω) * Real.cos (x 1 - x j) +
          (-δ * Δω / (γ * D₁) + δ / (γ * Δω)) * Real.sin (x 1 - x j))] := by
  intro Δω D₁; have hR₁ := (stuartLandauRadius_pos hp.1).ne'
  have hΔ := hp.freq_sub_ne; have hD₁ := hp.denom1_ne
  rw [chainE1_torusCoe, (flattenEquiv (fun _ : Fin 3 ↦ 2)).symm_apply_apply]
  rcases hj with rfl | rfl <;> simp only [chainAlpha_apply, chainGamma_apply, chainDelta_apply,
    chainG1, chainH1Vec, Pi.smul_apply, smul_eq_mul, vec3_eval0, vec3_eval2, cosLift_torusCoe_sub,
    sinLift_torusCoe_sub] <;> dsimp only [D₁, Δω] <;>
    rw [show stuartLandauFreq a b c d - stuartLandauFreq α β γ δ =
      -(stuartLandauFreq α β γ δ - stuartLandauFreq a b c d) by ring] <;>
    exact congrArg (rot2CLM _) (vec2_eq (by simp only [cons_val_zero]; field_simp [hp.gamma_ne])
      (by simp only [cons_val_one, cons_val_zero]
          generalize stuartLandauFreq α β γ δ - stuartLandauFreq a b c d = Δ at hΔ hD₁ ⊢
          field_simp [hp.gamma_ne, hR₁, hΔ, hD₁]; ring))

private theorem e1_comp1_eq {α β γ δ a b c d : ℝ} (hp : IsDetunedChain α β γ δ a b c d)
    (x : Vec 3) :
    let Δω := stuartLandauFreq α β γ δ - stuartLandauFreq a b c d; let D₂ := 4 * a ^ 2 + Δω ^ 2
    (flattenEquiv (fun _ : Fin 3 ↦ 2)).symm (chainE1 α β γ δ a b c d (torusCoe x)) 1 =
      rot2CLM (x 1) ![stuartLandauRadius α γ * ((2 * a / D₂) * Real.cos (x 0 - x 1) +
          (Δω / D₂) * Real.sin (x 0 - x 1)),
        stuartLandauRadius α γ * ((2 * a * d / (c * D₂) - 1 / Δω) * Real.cos (x 0 - x 1) +
          (d * Δω / (c * D₂) - d / (c * Δω)) * Real.sin (x 0 - x 1))] := by
  intro Δω D₂; have hR₂ := (stuartLandauRadius_pos hp.2.1).ne'
  have hΔ := hp.freq_sub_ne; have hD₂ := hp.denom2_ne
  rw [chainE1_torusCoe, (flattenEquiv (fun _ : Fin 3 ↦ 2)).symm_apply_apply]
  simp only [chainAlpha_apply, chainGamma_apply, chainDelta_apply, chainG1, chainH1Vec,
    Pi.smul_apply, smul_eq_mul, vec3_eval1, cosLift_torusCoe_sub, sinLift_torusCoe_sub]
  dsimp only [D₂, Δω]; exact congrArg (rot2CLM (x 1)) (vec2_eq
    (by simp only [cons_val_zero]; field_simp [hp.c_ne])
    (by simp only [cons_val_one, cons_val_zero]
        generalize stuartLandauFreq α β γ δ - stuartLandauFreq a b c d = Δ at hΔ hD₂ ⊢
        field_simp [hp.c_ne, hR₂, hΔ, hD₂]; ring))

/-- Oblique projection of $T_2(\phi)$ onto the tangent bundle as $e_0'(\phi) U_2^{1\mathrm{st}}
(\phi)$. -/
theorem chainProj_chainT2 {α β γ δ a b c d : ℝ}
    (hαγ : α * γ < 0) (hac : a * c < 0) (hω₁ : β * γ - α * δ ≠ 0) (hω₂ : b * c - a * d ≠ 0)
    (hΔω : stuartLandauFreq α β γ δ ≠ stuartLandauFreq a b c d) (φ : Torus2Pi 3) :
    chainProj γ δ c d φ (chainT2 α β γ δ a b c d φ) =
      torusDeriv (chainE0 α γ a c) φ (chainU2First α β γ δ a b c d φ) := by
  have hp : IsDetunedChain α β γ δ a b c d := ⟨hαγ, hac, hω₁, hω₂, hΔω⟩
  obtain ⟨x, rfl⟩ := surjective_torusCoe φ
  have hR₁ := (stuartLandauRadius_pos hp.1).ne'; have hR₂ := (stuartLandauRadius_pos hp.2.1).ne'
  rw [chainT2, chainProj_flatten_eq_torusDeriv_iff hp.1 hp.2.1]
  simp only [show ∀ j : Fin 3, (fun _ : Fin 1 ↦ -torusCoe x j) = torusCoe (fun _ ↦ -x j) from
    fun _ ↦ rfl, rotTorus_torusCoe, chainAlpha_apply, chainGamma_apply, chainDelta_apply,
    chainU2First, vec3_eval0, vec3_eval1, vec3_eval2, cosLift_two_smul_torusCoe_sub,
    sinLift_two_smul_torusCoe_sub]
  refine ⟨?_, ?_, ?_⟩
  all_goals first
    | (rw [e1_comp0_eq hp x _ (.inl rfl), sl_T2_coord hp.gamma_ne hR₁,
        stuartLandauRadius_sq hp.2.1]; rfl)
    | (rw [e1_comp0_eq hp x _ (.inr rfl), sl_T2_coord hp.gamma_ne hR₁,
        stuartLandauRadius_sq hp.2.1]; rfl)
    | (rw [e1_comp1_eq hp x, sl_T2_coord hp.c_ne hR₂, stuartLandauRadius_sq hp.1,
        show 2 * (x 0 - x 1) = -(2 * (x 1 - x 0)) by ring, Real.sin_neg, Real.cos_neg];
        simp only [chainCTilde, chainDTilde, chainETilde]; ring)

/-- Oblique projection of ${\bf F}_1'(e_0(\phi)) e_1(\phi)$ onto the tangent bundle as
$e_0'(\phi) U_2^{2\mathrm{nd}}(\phi)$. -/
theorem chainProj_dF1_e1 {α β γ δ a b c d : ℝ}
    (hαγ : α * γ < 0) (hac : a * c < 0) (hω₁ : β * γ - α * δ ≠ 0) (hω₂ : b * c - a * d ≠ 0)
    (hΔω : stuartLandauFreq α β γ δ ≠ stuartLandauFreq a b c d) (φ : Torus2Pi 3) :
    chainProj γ δ c d φ (fderiv ℝ chainF1 (chainE0 α γ a c φ) (chainE1 α β γ δ a b c d φ)) =
      torusDeriv (chainE0 α γ a c) φ (chainU2Second α β γ δ a b c d φ) := by
  have hp : IsDetunedChain α β γ δ a b c d := ⟨hαγ, hac, hω₁, hω₂, hΔω⟩
  obtain ⟨x, rfl⟩ := surjective_torusCoe φ
  have hR₁ := (stuartLandauRadius_pos hp.1).ne'; have hR₂ := (stuartLandauRadius_pos hp.2.1).ne'
  have he0 := e1_comp0_eq hp x 0 (.inl rfl); have he1 := e1_comp1_eq hp x
  rw [chainF1_fderiv, chainF1_apply, chainProj_flatten_eq_torusDeriv_iff hp.1 hp.2.1]
  simp only [vec3_eval0, vec3_eval1, vec3_eval2, chainU2Second, cosLift_torusCoe_sub,
    sinLift_torusCoe_sub, cosLift_two_smul_torusCoe_sub, sinLift_two_smul_torusCoe_sub,
    cosLift_add_sub_two_smul_torusCoe, sinLift_add_sub_two_smul_torusCoe]
  refine ⟨?_, ?_, ?_⟩
  · rw [he1, slProjCoord_rot_mul hR₁, slProj_DF1_helper hp.gamma_ne, ← (chainAB_eq hp).2,
      show x 1 - x 0 + (x 0 - x 1) = 0 by ring, Real.sin_zero, Real.cos_zero, mul_zero, mul_one,
      zero_add, show x 0 - x 1 - (x 1 - x 0) = 2 * (x 0 - x 1) by ring]; rfl
  · rw [he0, slProjCoord_rot_mul hR₂, slProj_DF1_helper hp.c_ne,
      show x 0 - x 1 + (x 1 - x 0) = 0 by ring, Real.sin_zero, Real.cos_zero, mul_zero, mul_one,
      zero_add, show x 1 - x 0 - (x 0 - x 1) = -(2 * (x 0 - x 1)) by ring, Real.sin_neg,
      Real.cos_neg]; simp only [chainBTilde, chainFTilde, chainGTilde]; ring
  · rw [he1, slProjCoord_rot_mul hR₁, slProj_DF1_helper hp.gamma_ne, ← (chainAB_eq hp).1,
      ← (chainAB_eq hp).2, show x 1 - x 2 + (x 0 - x 1) = x 0 - x 2 by ring,
      show x 0 - x 1 - (x 1 - x 2) = x 0 + x 2 - 2 * x 1 by ring]; rfl

/-! ### 6. Second-order normal form ${\bf f}_2$ and homological solve -/

/-- Second-order reduced phase vector field ${\bf f}_2(\phi)$ in resonant normal form. -/
@[expose] noncomputable def chainF2 (α β γ δ a b c d : ℝ) (φ : Torus2Pi 3) : Vec 3 :=
  let A := chainA α β γ δ a b c d; let B := chainB α β γ δ a b c d
  let C := chainC α β γ δ a b c d; let B' := chainBTilde α β γ δ a b c d
  let C' := chainCTilde α β γ δ a b c d
  ![B + C, B' + C', A * sinLift (φ 0 - φ 2) + B * cosLift (φ 0 - φ 2) + C]

/-- Second-order tangential gauge ${\bf g}_2(\phi)$ canceling non-resonant modes of $U_2$. -/
@[expose] noncomputable def chainG2 (α β γ δ a b c d : ℝ) (φ : Torus2Pi 3) : Vec 3 :=
  let Δω := stuartLandauFreq α β γ δ - stuartLandauFreq a b c d
  let D := chainD α β γ δ a b c d; let E := chainE α β γ δ a b c d
  let D' := chainDTilde α β γ δ a b c d; let E' := chainETilde α β γ δ a b c d
  let F := chainF α β γ δ a b c d; let G := chainG α β γ δ a b c d
  let F' := chainFTilde α β γ δ a b c d; let G' := chainGTilde α β γ δ a b c d
  (2 * Δω)⁻¹ •
    ![D * cosLift (2 • (φ 1 - φ 0)) - E * sinLift (2 • (φ 1 - φ 0)) -
        F * cosLift (2 • (φ 0 - φ 1)) + G * sinLift (2 • (φ 0 - φ 1)),
      D' * cosLift (2 • (φ 1 - φ 0)) - E' * sinLift (2 • (φ 1 - φ 0)) -
        F' * cosLift (2 • (φ 0 - φ 1)) + G' * sinLift (2 • (φ 0 - φ 1)),
      D * cosLift (2 • (φ 1 - φ 2)) - E * sinLift (2 • (φ 1 - φ 2)) -
        F * cosLift (φ 0 + φ 2 - 2 • φ 1) + G * sinLift (φ 0 + φ 2 - 2 • φ 1)]

private theorem chainG2_comp_spec (ω : Vec 3) (k a b c d : ℝ)
    {θ₁ θ₂ : Torus2Pi 3 → AddCircle (2 * π)} {d₁ d₂ : ℝ}
    (h₁ : IsSmoothOnTorus (fun φ ↦ a * cosLift (θ₁ φ) + (-b) * sinLift (θ₁ φ)) ∧
      torusDirDeriv ω (fun φ ↦ a * cosLift (θ₁ φ) + (-b) * sinLift (θ₁ φ)) = fun φ ↦
        d₁ * ((-b) * cosLift (θ₁ φ) - a * sinLift (θ₁ φ)))
    (h₂ : IsSmoothOnTorus (fun φ ↦ (-c) * cosLift (θ₂ φ) + d * sinLift (θ₂ φ)) ∧
      torusDirDeriv ω (fun φ ↦ (-c) * cosLift (θ₂ φ) + d * sinLift (θ₂ φ)) = fun φ ↦
        d₂ * (d * cosLift (θ₂ φ) - (-c) * sinLift (θ₂ φ))) :
    IsSmoothOnTorus (fun φ ↦ k * (a * cosLift (θ₁ φ) - b * sinLift (θ₁ φ) -
        c * cosLift (θ₂ φ) + d * sinLift (θ₂ φ))) ∧
      ∀ φ, torusDirDeriv ω (fun φ ↦ k * (a * cosLift (θ₁ φ) - b * sinLift (θ₁ φ) -
          c * cosLift (θ₂ φ) + d * sinLift (θ₂ φ))) φ =
        k * (d₁ * ((-b) * cosLift (θ₁ φ) - a * sinLift (θ₁ φ)) +
          d₂ * (d * cosLift (θ₂ φ) - (-c) * sinLift (θ₂ φ))) := by
  have heq : (fun φ ↦ k * (a * cosLift (θ₁ φ) - b * sinLift (θ₁ φ) - c * cosLift (θ₂ φ) +
      d * sinLift (θ₂ φ))) = k • ((fun φ ↦ a * cosLift (θ₁ φ) + (-b) * sinLift (θ₁ φ)) +
      (fun φ ↦ (-c) * cosLift (θ₂ φ) + d * sinLift (θ₂ φ))) :=
    funext fun _ ↦ by simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  exact ⟨heq ▸ (h₁.1.add h₂.1).const_smul k, fun φ ↦ by
    rw [heq, torusDirDeriv_smul, torusDirDeriv_add ω (h₁.1.differentiable (by simp))
      (h₂.1.differentiable (by simp)), Pi.smul_apply, Pi.add_apply, smul_eq_mul, h₁.2, h₂.2]⟩

/-- Torus smoothness of the second-order tangential gauge `chainG2`. -/
theorem isSmoothOnTorus_chainG2 (α β γ δ a b c d : ℝ) :
    IsSmoothOnTorus (chainG2 α β γ δ a b c d) :=
  isSmoothOnTorus_fin3
    (chainG2_comp_spec 0 _ _ _ _ _ (trig3_two_sub 0 1 0 _ _) (trig3_two_sub 0 0 1 _ _)).1
    (chainG2_comp_spec 0 _ _ _ _ _ (trig3_two_sub 0 1 0 _ _) (trig3_two_sub 0 0 1 _ _)).1
    (chainG2_comp_spec 0 _ _ _ _ _ (trig3_two_sub 0 1 2 _ _) (trig3_sum_sub_two 0 _ _)).1

/-- Explicit evaluation of the second-order tangential homological right-hand side
$U_2 = U_2^{1\mathrm{st}} + U_2^{2\mathrm{nd}}$. -/
theorem chain_tangentialRHS2 {α β γ δ a b c d : ℝ}
    (hαγ : α * γ < 0) (hac : a * c < 0) (hω₁ : β * γ - α * δ ≠ 0) (hω₂ : b * c - a * d ≠ 0)
    (hΔω : stuartLandauFreq α β γ δ ≠ stuartLandauFreq a b c d)
    (e_coeff : ℕ → Torus2Pi 3 → Vec (∑ _ : Fin 3, 2)) (f_coeff : ℕ → Torus2Pi 3 → Vec 3)
    (he₀ : e_coeff 0 = chainE0 α γ a c)
    (he₁ : e_coeff 1 = chainE1 α β γ δ a b c d) (hf₁ : f_coeff 1 = 0) :
    tangentialHomologicalRHS (chainE0 α γ a c) (chainN γ δ c d)
      (iterInhomogeneity (chainFCoeff α β γ δ a b c d) e_coeff f_coeff 2) =
      chainU2First α β γ δ a b c d + chainU2Second α β γ δ a b c d := by
  have htrans := (chain_isNormallyHyperbolicWith hαγ hac hω₁ hω₂).1.2.2.2.2.1
  have hcd r : ContDiff ℝ 2 (chainFCoeff α β γ δ a b c d r) :=
    (chainFCoeff_contDiff α β γ δ a b c d r).of_le (WithTop.coe_le_coe.2 le_top)
  funext φ
  have hG2 := iterInhomogeneity_two (chainFCoeff α β γ δ a b c d) e_coeff f_coeff he₀ (hcd 0)
    ((hcd 1).of_le one_le_two) ((hcd 2).of_le one_le_two)
    ((isSmoothOnTorus_chainE0 α γ a c).differentiable (by simp))
    (he₁ ▸ (isSmoothOnTorus_chainE1 α β γ δ a b c d).differentiable (by simp)) φ
  rw [chainFCoeff_add_two, chainFCoeff_one, chainFCoeff_zero, he₁, hf₁, Pi.zero_apply,
    Pi.zero_apply, map_zero, sub_zero, zero_add, chain_d2F0_eq] at hG2
  have hinj := htrans.injective_tangent (by decide : 3 ≤ _) φ
  rw [tangentialHomologicalRHS_def, hG2, ← chainProj_eq_torusObliqueProj hαγ hac, map_add,
    map_add, map_add, chainProj_chainT1 (right_ne_zero_of_mul hαγ.ne)
      (right_ne_zero_of_mul hac.ne), zero_add, chainProj_dF1_e1 hαγ hac hω₁ hω₂ hΔω,
    chainProj_chainT2 hαγ hac hω₁ hω₂ hΔω, add_comm, clmPinv_apply_self_of_injective hinj,
    clmPinv_apply_self_of_injective hinj]; rfl

/-- Solution of the second tangential homological equation
$\partial_\omega {\bf g}_2(\phi) + {\bf f}_2(\phi) = U_2^{1\mathrm{st}}(\phi) +
U_2^{2\mathrm{nd}}(\phi)$ when $\omega_1 \neq \omega_2$. -/
theorem torusDirDeriv_chainG2_add_chainF2 {α β γ δ a b c d : ℝ}
    (hΔω : stuartLandauFreq α β γ δ ≠ stuartLandauFreq a b c d) (φ : Torus2Pi 3) :
    torusDirDeriv (chainOmega α β γ δ a b c d) (chainG2 α β γ δ a b c d) φ +
      chainF2 α β γ δ a b c d φ =
      chainU2First α β γ δ a b c d φ + chainU2Second α β γ δ a b c d φ := by
  have hG := isSmoothOnTorus_chainG2 α β γ δ a b c d; have hωne := sub_ne_zero.2 hΔω
  let ω := chainOmega α β γ δ a b c d
  refine vec3_eq ?_ ?_ ?_ <;> rw [Pi.add_apply, torusDirDeriv_pi_apply _ hG φ] <;>
    simp only [chainG2, Pi.smul_apply, smul_eq_mul, vec3_eval0, vec3_eval1, vec3_eval2]
  all_goals first
    | (rw [(chainG2_comp_spec ω _ _ _ _ _ (trig3_two_sub ω 1 0 _ _)
        (trig3_two_sub ω 0 1 _ _)).2 φ]; simp only [ω, chainOmega_eq, chainF2, Pi.add_apply,
        chainU2First, chainU2Second, vec3_eval0, vec3_eval1]; field_simp [hωne]; ring)
    | (rw [(chainG2_comp_spec ω _ _ _ _ _ (trig3_two_sub ω 1 2 _ _)
        (trig3_sum_sub_two ω _ _)).2 φ]; simp only [ω, chainOmega_eq, chainF2, Pi.add_apply,
        chainU2First, chainU2Second, vec3_eval0, vec3_eval1, vec3_eval2]; field_simp [hωne]; ring)

private theorem chainF2_fourier_aux (α β γ δ a b c d : ℝ) :
    let A := chainA α β γ δ a b c d; let B := chainB α β γ δ a b c d
    let C := chainC α β γ δ a b c d; let B' := chainBTilde α β γ δ a b c d
    let C' := chainCTilde α β γ δ a b c d; let k₀ : Fin 3 → ℤ := ![1, 0, -1]
    let coeff : (Fin 3 → ℤ) → (Fin 3 → ℂ) := fun k ↦
      if k = 0 then ![(B + C : ℝ), (B' + C' : ℝ), (C : ℝ)]
      else if k = k₀ then ![0, 0, ((B : ℂ) - Complex.I * A) / 2]
      else if k = -k₀ then ![0, 0, ((B : ℂ) + Complex.I * A) / 2] else 0
    IsSmoothOnTorus (chainF2 α β γ δ a b c d) ∧
      ∀ k : Fin 3 → ℤ, torusVecFourierCoeff (chainF2 α β γ δ a b c d) k = coeff k := by
  intro A B C B' C' k₀ coeff
  have hk0 : k₀ ≠ 0 := by decide
  have hkn : -k₀ ≠ k₀ := by decide
  have hnk0 : (-k₀ : Fin 3 → ℤ) ≠ 0 := by decide
  let s : Finset (Fin 3 → ℤ) := {0, k₀, -k₀}
  have hc0 k (hk : k ∉ s) : coeff k = 0 := by
    simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp only [coeff, hk.1, ↓reduceIte, hk.2.1, hk.2.2]
  have hbd N : ∃ M : ℝ, ∀ k : Fin 3 → ℤ, ‖k‖ ^ N * ‖coeff k‖ ≤ M :=
    ⟨∑ r ∈ s, ‖r‖ ^ N * ‖coeff r‖, fun k ↦ if hk : k ∈ s then
      Finset.single_le_sum (f := fun r ↦ ‖r‖ ^ N * ‖coeff r‖) (fun _ _ ↦ by positivity) hk
      else by simp only [hc0 k hk, norm_zero, mul_zero]; positivity⟩
  have hconj k : coeff (-k) = star (coeff k) := by
    rcases eq_or_ne k 0 with rfl | h0; · ext j; fin_cases j <;> simp [coeff]
    rcases eq_or_ne k k₀ with rfl | h1; · ext j; fin_cases j <;> simp [coeff, hk0, hnk0, hkn]
    rcases eq_or_ne k (-k₀) with rfl | h2
    · ext j; fin_cases j <;> simp [coeff, hk0, hnk0, hkn, sub_eq_add_neg]
    simp only [coeff, h0, h1, h2, mt neg_eq_zero.1 h0, mt neg_eq_iff_eq_neg.1 h2,
      mt neg_inj.1 h1, ↓reduceIte, star_zero]
  have heq : chainF2 α β γ δ a b c d = fun φ j ↦
      (∑' k, coeff k j * torusFourierMonomial k φ).re := funext fun φ ↦ by
    obtain ⟨x, rfl⟩ := surjective_torusCoe φ
    have hmk : torusFourierMonomial k₀ (torusCoe x) =
        (Real.cos (x 0 - x 2) : ℂ) + Complex.I * Real.sin (x 0 - x 2) := by
      simp only [torusFourierMonomial_torusCoe, Fin.sum_univ_three, k₀, vec3_eval0, vec3_eval1,
        vec3_eval2, Int.cast_one, Int.cast_zero, Int.cast_neg, one_mul, zero_mul, add_zero,
        neg_one_mul, ← sub_eq_add_neg, ← Complex.ofReal_sub, mul_comm Complex.I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hsum j : ∑' k, coeff k j * torusFourierMonomial k (torusCoe x) = coeff 0 j +
        coeff k₀ j * torusFourierMonomial k₀ (torusCoe x) +
        coeff (-k₀) j * star (torusFourierMonomial k₀ (torusCoe x)) := by
      rw [← torusFourierMonomial_neg, tsum_eq_sum (s := s) fun k hk ↦ by
          rw [hc0 k hk, Pi.zero_apply, zero_mul], Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton,
        show torusFourierMonomial (0 : Fin 3 → ℤ) (torusCoe x) = 1 by
          simp [torusFourierMonomial_torusCoe], mul_one]; ring
    refine vec3_eq ?_ ?_ ?_ <;> simp only [hsum, hmk, Complex.star_def, map_add, map_mul,
      Complex.conj_I, Complex.conj_ofReal, coeff, ↓reduceIte, hk0, hnk0, hkn, vec3_eval0,
      vec3_eval1, vec3_eval2, zero_mul, add_zero, Complex.ofReal_re, chainF2,
      sinLift_torusCoe_sub, cosLift_torusCoe_sub, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.div_ofNat_re, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.div_ofNat_im,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im] <;>
      first | rfl | ring
  exact heq ▸ tsum_torusVecFourier_isSmoothOnTorus_of_bounded hbd hconj

/-- Torus smoothness of the second-order reduced phase vector field `chainF2`. -/
theorem isSmoothOnTorus_chainF2 (α β γ δ a b c d : ℝ) :
    IsSmoothOnTorus (chainF2 α β γ δ a b c d) := (chainF2_fourier_aux α β γ δ a b c d).1

/-- All Fourier modes of `chainF2` are resonant (`IsNormalFormToOrder ... (⊤ : ℕ∞)`). -/
theorem isNormalFormToOrder_chainF2 (α β γ δ a b c d : ℝ) :
    IsNormalFormToOrder (chainF2 α β γ δ a b c d) (chainOmega α β γ δ a b c d) (⊤ : ℕ∞) := by
  rw [isNormalFormToOrder_top]; intro k hω; rw [(chainF2_fourier_aux α β γ δ a b c d).2 k]
  have hkc : comboFreq (chainOmega α β γ δ a b c d) ![1, 0, -1] = 0 := by
    simp only [comboFreq_def, chainOmega_eq, Fin.sum_univ_three, vec3_eval0, vec3_eval1,
      vec3_eval2, Int.cast_one, Int.cast_zero, Int.cast_neg]; ring
  simp only [show k ≠ 0 from fun h ↦ hω (by rw [h, comboFreq_zero]), ↓reduceIte,
    show k ≠ ![1, 0, -1] from fun h ↦ hω (by rw [h, hkc]),
    show k ≠ -(![1, 0, -1] : Fin 3 → ℤ) from fun h ↦ hω (by rw [h, comboFreq_neg, hkc, neg_zero])]

end Papers.arxiv_2306_03320

end
