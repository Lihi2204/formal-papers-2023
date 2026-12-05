module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Basalaev, Sergei Agapov, "Dynamics
   in the Kepler problem on the Heisenberg group", arXiv:2311.15746,
   https://arxiv.org/abs/2311.15746, DOI: https://doi.org/10.1007/s13324-024-00921-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2311_15746.QuadraticIntegrals

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Heisenberg Kepler System: Gradient Dependence and Functional Independence

Formalization of the gradient differential of the algebraic relation
$F_1^2 + F_2^2 = 2 H F_3 + k^2$, linear dependence of all four gradients
$\nabla H, \nabla F_1, \nabla F_2, \nabla F_3$ away from $r = 0$ for $k \neq 0$, and
Lebesgue-almost-everywhere functional independence of any three of $H, F_1, F_2, F_3$.

## Main declarations

- **Gradient dependence & independence**: `HeisenbergKepler.fourIntegrals`,
  `HeisenbergKepler.firstIntegral_grad_relation`,
  `HeisenbergKepler.not_linearIndependent_fourIntegrals_grad`,
  `HeisenbergKepler.ae_linearIndependent_grad_any_three`,
  `HeisenbergKepler.ae_linearIndependent_grad_H_F1_F2`,
  `HeisenbergKepler.ae_linearIndependent_grad_H_F1_F3`,
  `HeisenbergKepler.ae_linearIndependent_grad_H_F2_F3`,
  `HeisenbergKepler.ae_linearIndependent_grad_F1_F2_F3`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`):
- `\label{PropSecondOrder}` & `\label{EqIntegralRelation}`: `firstIntegral_grad_relation`,
  `not_linearIndependent_fourIntegrals_grad`, `ae_linearIndependent_grad_any_three`,
  `ae_linearIndependent_grad_H_F1_F2`, `ae_linearIndependent_grad_H_F1_F3`,
  `ae_linearIndependent_grad_H_F2_F3`, `ae_linearIndependent_grad_F1_F2_F3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_15746

open MeasureTheory Set
open scoped Topology

namespace HeisenbergKepler

/-! ### Private Partial-Derivative Helpers -/

section Helpers

private lemma fderiv_apply_eq_of_hasDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x v : E} {d : F}
    (hf : DifferentiableAt ℝ f x) (hd : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) d 0) :
    fderiv ℝ f x v = d := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  exact ((by simpa using hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v)
    ).comp_hasDerivAt (0 : ℝ) hline).unique hd

private lemma partialDeriv_eq_of_hasDerivAt {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    {i : Fin n} {d : ℝ} (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t : ℝ ↦ f (x + t • Pi.single i 1)) d 0) :
    Dynamics.partialDeriv i f x = d := by
  rw [Dynamics.partialDeriv_apply]; exact fderiv_apply_eq_of_hasDerivAt hf hd

end Helpers

/-! ### 4. Gradient Dependence and Almost-Everywhere Functional Independence -/

section FunctionalIndependence

/-- The four cylindrical first integrals `![cylHamiltonian k, firstIntegralF1 k,
firstIntegralF2 k, firstIntegralF3 k]`. -/
noncomputable def fourIntegrals (k : ℝ) : Fin 4 → (Fin 5 → ℝ) → ℝ :=
  ![cylHamiltonian k, firstIntegralF1 k, firstIntegralF2 k, firstIntegralF3 k]

lemma fourIntegrals_def (k : ℝ) : fourIntegrals k =
    ![cylHamiltonian k, firstIntegralF1 k, firstIntegralF2 k, firstIntegralF3 k] := rfl
@[simp, grind =] lemma fourIntegrals_zero (k : ℝ) : fourIntegrals k 0 = cylHamiltonian k := rfl
@[simp, grind =] lemma fourIntegrals_one (k : ℝ) : fourIntegrals k 1 = firstIntegralF1 k := rfl
@[simp, grind =] lemma fourIntegrals_two (k : ℝ) : fourIntegrals k 2 = firstIntegralF2 k := rfl
@[simp, grind =] lemma fourIntegrals_three (k : ℝ) : fourIntegrals k 3 = firstIntegralF3 k := rfl

/-- Gradient differential of the relation `F₁^2 + F₂^2 = 2 H F₃ + k^2` on `{u | u 0 ≠ 0}`:
`F₁ ∇F₁ + F₂ ∇F₂ = F₃ ∇H + H ∇F₃`. -/
theorem firstIntegral_grad_relation (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    firstIntegralF1 k u • Dynamics.grad (firstIntegralF1 k) u +
        firstIntegralF2 k u • Dynamics.grad (firstIntegralF2 k) u =
      firstIntegralF3 k u • Dynamics.grad (cylHamiltonian k) u +
        cylHamiltonian k u • Dynamics.grad (firstIntegralF3 k) u := by
  have hopen : IsOpen {w : Fin 5 → ℝ | w 0 ≠ 0} := isOpen_ne.preimage (continuous_apply 0)
  have hev : (fun w ↦ firstIntegralF1 k w * firstIntegralF1 k w +
      firstIntegralF2 k w * firstIntegralF2 k w) =ᶠ[𝓝 u]
      fun w ↦ 2 * (cylHamiltonian k w * firstIntegralF3 k w) + k ^ 2 := by
    refine Filter.mem_of_superset (hopen.mem_nhds hu) fun w hw ↦ ?_
    change _ = _; have hrel := firstIntegralF1_sq_add_firstIntegralF2_sq k hw
    rw [sq, sq] at hrel; linear_combination hrel
  have hF1 := differentiableAt_firstIntegralF1 k hu
  have hF2 := differentiableAt_firstIntegralF2 k hu
  have hH := differentiableAt_cylHamiltonian k hu; have hF3 := differentiableAt_firstIntegralF3 k hu
  ext i; have hpd := Dynamics.partialDeriv_congr_eventuallyEq i hev
  rw [Dynamics.partialDeriv_add i (hF1.fun_mul hF1) (hF2.fun_mul hF2),
    Dynamics.partialDeriv_mul i hF1 hF1, Dynamics.partialDeriv_mul i hF2 hF2,
    Dynamics.partialDeriv_add i ((hH.fun_mul hF3).const_mul 2) (differentiableAt_const _),
    Dynamics.partialDeriv_const, Dynamics.partialDeriv_const_mul,
    Dynamics.partialDeriv_mul i hH hF3] at hpd
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Dynamics.grad_apply]; linarith

/-- Linear dependence of all four gradients `∇H, ∇F₁, ∇F₂, ∇F₃` at every cylindrical state
`u` with `u 0 ≠ 0` whenever `k ≠ 0` (in particular `0 < k`). -/
theorem not_linearIndependent_fourIntegrals_grad {k : ℝ} (hk : k ≠ 0) {u : Fin 5 → ℝ}
    (hu : u 0 ≠ 0) :
    ¬ LinearIndependent ℝ (fun i : Fin 4 ↦ Dynamics.grad (fourIntegrals k i) u) := by
  rw [Fintype.not_linearIndependent_iffₛ]
  let c : Fin 4 → ℝ :=
    ![-firstIntegralF3 k u, firstIntegralF1 k u, firstIntegralF2 k u, -cylHamiltonian k u]
  refine ⟨c, 0, ?_, ?_⟩
  · ext j; have hj := congrFun (firstIntegral_grad_relation k hu) j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
    simp only [Fin.sum_univ_four, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      fourIntegrals_zero, fourIntegrals_one, fourIntegrals_two, fourIntegrals_three, Pi.zero_apply,
      zero_smul, Finset.sum_const_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · by_contra hzero; push Not at hzero; have hrel := firstIntegralF1_sq_add_firstIntegralF2_sq k hu
    have h0 : firstIntegralF3 k u = 0 := neg_eq_zero.mp (by simpa [c] using hzero 0)
    have h1 : firstIntegralF1 k u = 0 := by simpa [c] using hzero 1
    have h2 : firstIntegralF2 k u = 0 := by simpa [c] using hzero 2
    have h3 : cylHamiltonian k u = 0 := neg_eq_zero.mp (by simpa [c] using hzero 3)
    rw [h0, h1, h2, h3] at hrel; exact hk (sq_eq_zero_iff.mp (by linarith))

private lemma partialDeriv_one_firstIntegralF1 (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    Dynamics.partialDeriv 1 (firstIntegralF1 k) u = 2 * firstIntegralF2 k u := by
  refine partialDeriv_eq_of_hasDerivAt (differentiableAt_firstIntegralF1 k hu) ?_
  rw [show (fun t : ℝ ↦ firstIntegralF1 k (u + t • (Pi.single 1 1 : Fin 5 → ℝ))) =
    fun t : ℝ ↦ cylAuxA u * Real.cos (2 * (u 1 + t)) +
      cylAuxB k u * Real.sin (2 * (u 1 + t)) from funext fun t ↦ by
    rw [firstIntegralF1_eq_aux]
    simp only [cylAuxA_def, cylAuxB_def, cylSqrt_def, cylDenom_def, Pi.add_apply,
      Pi.smul_apply, Pi.single_apply, Fin.isValue]; norm_num [smul_eq_mul]]
  have harg : HasDerivAt (fun t : ℝ ↦ 2 * (u 1 + t)) 2 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) (u 1)).fun_add (hasDerivAt_id (0 : ℝ))).const_mul 2
  refine ((harg.cos.const_mul (cylAuxA u)).fun_add (harg.sin.const_mul (cylAuxB k u))).congr_deriv
    (by rw [firstIntegralF2_eq_aux]; simp only [add_zero]; ring)

private lemma partialDeriv_one_firstIntegralF3 (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    Dynamics.partialDeriv 1 (firstIntegralF3 k) u = 0 :=
  partialDeriv_eq_of_hasDerivAt (differentiableAt_firstIntegralF3 k hu) (by
    rw [show (fun t : ℝ ↦ firstIntegralF3 k (u + t • (Pi.single 1 1 : Fin 5 → ℝ))) =
      fun _ ↦ firstIntegralF3 k u from funext fun t ↦ by
        rw [firstIntegralF3_def, firstIntegralF3_def]; simp]
    exact hasDerivAt_const 0 _)
private lemma partialDeriv_three_firstIntegralF3 (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    Dynamics.partialDeriv 3 (firstIntegralF3 k) u = 4 * u 2 * (2 * u 2 * u 3 - u 0 * u 4) := by
  refine partialDeriv_eq_of_hasDerivAt (differentiableAt_firstIntegralF3 k hu) ?_
  rw [show (fun t : ℝ ↦ firstIntegralF3 k (u + t • (Pi.single 3 1 : Fin 5 → ℝ))) =
    fun t : ℝ ↦ (2 * u 2 * (u 3 + t) - u 0 * u 4) ^ 2 +
      4 * (u 2) ^ 2 * ((u 4) ^ 2 / (u 0) ^ 2 + 2 * k / √((u 0) ^ 4 + 16 * (u 2) ^ 2))
    from funext fun t ↦ by rw [firstIntegralF3_def]; simp [smul_eq_mul]]
  have harg : HasDerivAt (fun t : ℝ ↦ 2 * u 2 * (u 3 + t) - u 0 * u 4) (2 * u 2) 0 :=
    (((hasDerivAt_const (0 : ℝ) (u 3)).fun_add (hasDerivAt_id 0)).const_mul (2 * u 2) |>.fun_sub
      (hasDerivAt_const 0 (u 0 * u 4))).congr_deriv (by simp)
  have hc := hasDerivAt_const (0 : ℝ)
    (4 * (u 2) ^ 2 * ((u 4) ^ 2 / (u 0) ^ 2 + 2 * k / √((u 0) ^ 4 + 16 * (u 2) ^ 2)))
  refine ((harg.fun_pow 2).fun_add hc).congr_deriv ?_; simp only [add_zero]; ring
private lemma partialDeriv_four_firstIntegralF3 (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    Dynamics.partialDeriv 4 (firstIntegralF3 k) u =
      -2 * u 0 * (2 * u 2 * u 3 - u 0 * u 4) + 8 * (u 2) ^ 2 * u 4 / (u 0) ^ 2 := by
  refine partialDeriv_eq_of_hasDerivAt (differentiableAt_firstIntegralF3 k hu) ?_
  rw [show (fun t : ℝ ↦ firstIntegralF3 k (u + t • (Pi.single 4 1 : Fin 5 → ℝ))) =
    fun t : ℝ ↦ (2 * u 2 * u 3 - u 0 * (u 4 + t)) ^ 2 +
      4 * (u 2) ^ 2 * ((u 4 + t) ^ 2 / (u 0) ^ 2 + 2 * k / √((u 0) ^ 4 + 16 * (u 2) ^ 2))
    from funext fun t ↦ by rw [firstIntegralF3_def]; simp [smul_eq_mul]]
  have hu4 : HasDerivAt (fun t : ℝ ↦ u 4 + t) 1 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (u 4)).fun_add (hasDerivAt_id 0)
  have h1 := ((hasDerivAt_const (0 : ℝ) (2 * u 2 * u 3)).fun_sub (hu4.const_mul (u 0))).fun_pow 2
  have h2 := ((hu4.fun_pow 2).div_const ((u 0) ^ 2)).fun_add
    (hasDerivAt_const (0 : ℝ) (2 * k / √((u 0) ^ 4 + 16 * (u 2) ^ 2)))
  refine (h1.fun_add (h2.const_mul (4 * (u 2) ^ 2))).congr_deriv ?_; simp only [add_zero]; ring
private lemma linearIndependent_H_F1_F3_of_ne_zero (k : ℝ) {u : Fin 5 → ℝ}
    (hu : u 0 ≠ 0) (hA : cylAuxA u ≠ 0) (hF2 : firstIntegralF2 k u ≠ 0) :
    LinearIndependent ℝ (fun j : Fin 3 ↦ Dynamics.grad (fourIntegrals k (![0, 1, 3] j)) u) := by
  let cols : Fin 3 → Fin 5 := ![1, 3, 4]
  let π : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun w j ↦ w (cols j), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ π (Dynamics.grad (fourIntegrals k (![0, 1, 3] i)) u) j
  have hH := cylKeplerField_eq_hamiltonian k hu
  have hM00 : M 0 0 = 0 := by simpa [M, π, cols, Dynamics.grad_apply] using hH.2.2.2.2.1
  have hM01 : M 0 1 = u 3 := by
    have h := hH.1; rw [cylKeplerField_zero] at h; simpa [M, π, cols, Dynamics.grad_apply] using h
  have hM02 : M 0 2 = u 4 / (u 0) ^ 2 := by
    have h := hH.2.1; rw [cylKeplerField_one] at h; simpa [M, π, cols, Dynamics.grad_apply] using h
  have hM10 : M 1 0 = 2 * firstIntegralF2 k u := by
    simpa [M, π, cols, Dynamics.grad_apply] using partialDeriv_one_firstIntegralF1 k hu
  have hM20 : M 2 0 = 0 := by
    simpa [M, π, cols, Dynamics.grad_apply] using partialDeriv_one_firstIntegralF3 k hu
  have hM21 : M 2 1 = 4 * u 2 * (2 * u 2 * u 3 - u 0 * u 4) := by
    simpa [M, π, cols, Dynamics.grad_apply] using partialDeriv_three_firstIntegralF3 k hu
  have hM22 : M 2 2 = -2 * u 0 * (2 * u 2 * u 3 - u 0 * u 4) + 8 * (u 2) ^ 2 * u 4 /
      (u 0) ^ 2 := by
    simpa [M, π, cols, Dynamics.grad_apply] using partialDeriv_four_firstIntegralF3 k hu
  have hdet : M.det = -4 * u 0 * cylAuxA u * firstIntegralF2 k u := by
    rw [Matrix.det_fin_three, hM00, hM01, hM02, hM10, hM20, hM21, hM22, cylAuxA_def]; ring
  have hdet_ne : M.det ≠ 0 := by
    rw [hdet]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hu) hA) hF2
  exact LinearIndependent.of_comp π (Matrix.linearIndependent_rows_of_det_ne_zero hdet_ne)

private lemma linearIndependent_replace_last {v₀ v₁ v₂ u₀ : Fin 5 → ℝ} {a₀ a₁ a₂ b : ℝ}
    (ha₂ : a₂ ≠ 0) (hb : b ≠ 0) (hrel : b • v₂ = a₀ • v₀ + a₁ • v₁ + a₂ • u₀)
    (hli : LinearIndependent ℝ ![v₀, v₁, u₀]) : LinearIndependent ℝ ![v₀, v₁, v₂] := by
  rw [Fintype.linearIndependent_iffₛ]; intro f g hfg j
  have hdiff : (f 0 - g 0) • v₀ + (f 1 - g 1) • v₁ + (f 2 - g 2) • v₂ = 0 := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hfg
    have hs := congrArg (· - (g 0 • v₀ + g 1 • v₁ + g 2 • v₂)) hfg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_self] at hs
    rw [← hs]; module
  have hscaled : (b * (f 0 - g 0) + (f 2 - g 2) * a₀) • v₀ + (b * (f 1 - g 1) +
      (f 2 - g 2) * a₁) • v₁ + ((f 2 - g 2) * a₂) • u₀ = 0 := by
    have h2 := congrArg (b • ·) hdiff
    rw [smul_zero, smul_add, smul_add, smul_comm b (f 2 - g 2), hrel] at h2; rw [← h2]; module
  have hz := Fintype.linearIndependent_iffₛ.mp hli
    ![b * (f 0 - g 0) + (f 2 - g 2) * a₀, b * (f 1 - g 1) + (f 2 - g 2) * a₁, (f 2 - g 2) * a₂]
    0 (by rw [Fin.sum_univ_three]; simpa using hscaled)
  have h2' : f 2 = g 2 := sub_eq_zero.mp ((mul_eq_zero.mp (by simpa using hz 2)).resolve_right ha₂)
  have h0' : f 0 = g 0 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by simpa [h2'] using hz 0)).resolve_left hb)
  have h1' : f 1 = g 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by simpa [h2'] using hz 1)).resolve_left hb)
  fin_cases j <;> assumption

private lemma linearIndependent_three_transfer (v : Fin 4 → (Fin 5 → ℝ))
    {c₀ c₁ c₂ c₃ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (hrel : c₁ • v 1 + c₂ • v 2 = c₃ • v 0 + c₀ • v 3)
    (h013 : LinearIndependent ℝ (fun j : Fin 3 ↦ v (![0, 1, 3] j))) :
    ∀ ι : Fin 3 → Fin 4, Function.Injective ι → LinearIndependent ℝ (fun j : Fin 3 ↦ v (ι j)) := by
  have swap12 : ∀ {a b c : Fin 5 → ℝ},
      LinearIndependent ℝ ![a, b, c] → LinearIndependent ℝ ![a, c, b] := fun h ↦ by
    convert h.comp (Equiv.swap 1 2) (Equiv.injective _) using 1; ext j; fin_cases j <;> rfl
  have h013' : LinearIndependent ℝ ![v 0, v 1, v 3] := by
    convert h013 using 1; ext j; fin_cases j <;> rfl
  have hrel2 : c₂ • v 2 = c₃ • v 0 + (-c₁) • v 1 + c₀ • v 3 := by
    have hs := eq_sub_of_add_eq' hrel; rw [hs]; module
  have h012 := linearIndependent_replace_last hc₀ hc₂ hrel2 h013'
  have h023 := swap12 (linearIndependent_replace_last (neg_ne_zero.mpr hc₁) hc₂
    (show c₂ • v 2 = c₃ • v 0 + c₀ • v 3 + (-c₁) • v 1 by rw [hrel2]; module) (swap12 h013'))
  have h130 : LinearIndependent ℝ ![v 1, v 3, v 0] := by
    convert h013'.comp ![1, 2, 0] (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp at h ⊢)
      using 1; ext j; fin_cases j <;> rfl
  have h123 := swap12 (linearIndependent_replace_last hc₃ hc₂
    (show c₂ • v 2 = (-c₁) • v 1 + c₀ • v 3 + c₃ • v 0 by rw [hrel2]; module) h130)
  intro ι hι
  have hex : ∃ m : Fin 4, ∀ j : Fin 3, ι j ≠ m := by
    by_contra hsurj; push Not at hsurj
    have hle := Fintype.card_le_of_surjective ι fun x ↦ hsurj x; simp at hle
  obtain ⟨m, hm⟩ := hex
  have hcomp_of : ∀ (S : Fin 3 → Fin 4), LinearIndependent ℝ ![v (S 0), v (S 1), v (S 2)] →
      (∀ j : Fin 3, ∃ k : Fin 3, S k = ι j) → LinearIndependent ℝ (fun j : Fin 3 ↦ v (ι j)) := by
    intro S hS hmem; choose g hg using hmem
    have hginj : Function.Injective g := fun j₁ j₂ heq ↦ hι (by rw [← hg j₁, ← hg j₂, heq])
    have hSval : ∀ k : Fin 3, ![v (S 0), v (S 1), v (S 2)] k = v (S k) := fun k ↦ by
      fin_cases k <;> rfl
    rw [show (fun j ↦ v (ι j)) = (fun k ↦ ![v (S 0), v (S 1), v (S 2)] k) ∘ g from
      funext fun j ↦ by rw [Function.comp_apply, hSval, hg j]]; exact hS.comp g hginj
  fin_cases m
  · exact hcomp_of ![1, 2, 3] h123 fun j ↦ by have hne := hm j; match h : ι j with
      | 0 => exact absurd h hne | 1 => exact ⟨0, rfl⟩ | 2 => exact ⟨1, rfl⟩ | 3 => exact ⟨2, rfl⟩
  · exact hcomp_of ![0, 2, 3] h023 fun j ↦ by have hne := hm j; match h : ι j with
      | 0 => exact ⟨0, rfl⟩ | 1 => exact absurd h hne | 2 => exact ⟨1, rfl⟩ | 3 => exact ⟨2, rfl⟩
  · exact hcomp_of ![0, 1, 3] h013' fun j ↦ by have hne := hm j; match h : ι j with
      | 0 => exact ⟨0, rfl⟩ | 1 => exact ⟨1, rfl⟩ | 2 => exact absurd h hne | 3 => exact ⟨2, rfl⟩
  · exact hcomp_of ![0, 1, 2] h012 fun j ↦ by have hne := hm j; match h : ι j with
      | 0 => exact ⟨0, rfl⟩ | 1 => exact ⟨1, rfl⟩ | 2 => exact ⟨2, rfl⟩ | 3 => exact absurd h hne

private lemma quasiMeasurePreserving_eval_fin {n : ℕ} (i : Fin (n + 1)) :
    QuasiMeasurePreserving (fun u : Fin (n + 1) → ℝ ↦ u i) volume volume := by
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hfst : QuasiMeasurePreserving (Prod.fst : ℝ × (Fin n → ℝ) → ℝ) volume volume := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst
  exact hfst.comp he.quasiMeasurePreserving
private lemma ae_coord_ne_zero {n : ℕ} (i : Fin (n + 1)) :
    ∀ᵐ u : Fin (n + 1) → ℝ ∂volume, u i ≠ 0 := (quasiMeasurePreserving_eval_fin i).ae (by
  rw [ae_iff, show {x : ℝ | ¬ x ≠ 0} = {0} from by ext x; simp]; exact Real.volume_singleton)
private lemma ae_trig_two_mul_ne_zero {n : ℕ} (i : Fin (n + 1)) :
    ∀ᵐ u : Fin (n + 1) → ℝ ∂volume, Real.cos (2 * u i) ≠ 0 ∧ Real.sin (2 * u i) ≠ 0 := by
  have hc : ∀ᵐ x : ℝ ∂volume, Real.cos (2 * x) ≠ 0 := by
    rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) ((Set.countable_range
      (fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi / 4)).measure_zero volume)
    rw [Set.mem_ofPred_eq, not_not, Real.cos_eq_zero_iff] at hx; obtain ⟨m, hm⟩ := hx
    exact ⟨m, by linarith⟩
  have hs : ∀ᵐ x : ℝ ∂volume, Real.sin (2 * x) ≠ 0 := by
    rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) ((Set.countable_range
      (fun m : ℤ ↦ (m : ℝ) * Real.pi / 2)).measure_zero volume)
    rw [Set.mem_ofPred_eq, not_not, Real.sin_eq_zero_iff] at hx; obtain ⟨m, hm⟩ := hx
    exact ⟨m, by linarith⟩
  exact (quasiMeasurePreserving_eval_fin i).ae (hc.and hs)
private lemma ae_quadratic_ne_zero {c₂ c₁ c₀ : ℝ} (hc₂ : c₂ ≠ 0) :
    ∀ᵐ x : ℝ ∂volume, c₂ * x ^ 2 + c₁ * x + c₀ ≠ 0 := by
  rw [ae_iff]; let Δ : ℝ := c₁ ^ 2 - 4 * c₂ * c₀
  refine measure_mono_null (fun x hx ↦ ?_) ((Set.toFinite
    {(√Δ - c₁) / (2 * c₂), (-√Δ - c₁) / (2 * c₂)}).measure_zero volume)
  rw [Set.mem_ofPred_eq, not_not] at hx
  have hsq : (2 * c₂ * x + c₁) ^ 2 = Δ := by dsimp only [Δ]; linear_combination 4 * c₂ * hx
  have hΔ : 0 ≤ Δ := by linarith [sq_nonneg (2 * c₂ * x + c₁)]
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  have h2c : 2 * c₂ ≠ 0 := mul_ne_zero two_ne_zero hc₂
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans (Real.sq_sqrt hΔ).symm) with hpos | hneg
  · left; field_simp [h2c]; linear_combination hpos
  · right; field_simp [h2c]; linear_combination hneg
private noncomputable def ins3 (x : ℝ) (v : Fin 4 → ℝ) : Fin 5 → ℝ := (3 : Fin 5).insertNth x v
private lemma ins3_coords (x : ℝ) (v : Fin 4 → ℝ) : ins3 x v 0 = v 0 ∧ ins3 x v 1 = v 1 ∧
    ins3 x v 2 = v 2 ∧ ins3 x v 3 = x ∧ ins3 x v 4 = v 3 := by
  dsimp only [ins3]; have ha := @Fin.insertNth_apply_succAbove 4 (fun _ ↦ ℝ) 3 x v
  exact ⟨by simpa [Fin.succAbove] using ha 0, by simpa [Fin.succAbove] using ha 1,
    by simpa [Fin.succAbove] using ha 2, @Fin.insertNth_apply_same 4 (fun _ ↦ ℝ) 3 x v,
    by simpa [Fin.succAbove] using ha 3⟩
private lemma ae_ne_zero_of_ins3_quadratic (g : (Fin 5 → ℝ) → ℝ) (hg : Measurable g)
    (hquad : ∀ᵐ v : Fin 4 → ℝ ∂volume, ∃ c₂ c₁ c₀ : ℝ, c₂ ≠ 0 ∧
      ∀ x : ℝ, g (ins3 x v) = c₂ * x ^ 2 + c₁ * x + c₀) : ∀ᵐ u : Fin 5 → ℝ ∂volume, g u ≠ 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 ↦ ℝ) 3
  have hmeas : MeasurableSet {p : ℝ × (Fin 4 → ℝ) | g (e.symm p) ≠ 0} :=
    ((measurableSet_singleton (0 : ℝ)).preimage (hg.comp e.symm.measurable)).compl
  have hae_prod : ∀ᵐ p : ℝ × (Fin 4 → ℝ) ∂volume, g (e.symm p) ≠ 0 := by
    rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hmeas, Measure.ae_ae_comm hmeas]
    filter_upwards [hquad] with v ⟨c₂, c₁, c₀, hc₂, hq⟩
    filter_upwards [ae_quadratic_ne_zero hc₂] with x hx
    change g (ins3 x v) ≠ 0; rw [hq x]; exact hx
  exact ((volume_preserving_piFinSuccAbove (fun _ : Fin 5 ↦ ℝ) 3).quasiMeasurePreserving.ae
    hae_prod).mono fun u hu ↦ by simpa [e] using hu
private lemma measurable_cylSqrt : Measurable cylSqrt := by
  rw [show cylSqrt = fun u : Fin 5 → ℝ ↦ √((u 0) ^ 4 + 16 * (u 2) ^ 2) from
    funext fun u ↦ by rw [cylSqrt_def, cylDenom_def]]
  exact Real.continuous_sqrt.measurable.comp
    (((measurable_pi_apply 0).pow_const 4).add (((measurable_pi_apply 2).pow_const 2).const_mul 16))
private lemma measurable_cylAuxA : Measurable cylAuxA := by
  rw [show cylAuxA = fun u : Fin 5 → ℝ ↦
      u 3 * u 4 * u 0 - 2 * (u 3) ^ 2 * u 2 + 2 * (u 4) ^ 2 * u 2 / (u 0) ^ 2 from
    funext cylAuxA_def]
  exact ((((measurable_pi_apply 3).mul (measurable_pi_apply 4)).mul (measurable_pi_apply 0)).sub
    ((((measurable_pi_apply 3).pow_const 2).const_mul 2).mul (measurable_pi_apply 2))).add
    (((((measurable_pi_apply 4).pow_const 2).const_mul 2).mul (measurable_pi_apply 2)).div
      ((measurable_pi_apply 0).pow_const 2))
private lemma measurable_cylAuxB (k : ℝ) : Measurable (cylAuxB k) := by
  rw [show cylAuxB k = fun u : Fin 5 → ℝ ↦
      4 * u 3 * u 4 * u 2 / u 0 - (u 4) ^ 2 + k * (u 0) ^ 2 / cylSqrt u from
    funext (cylAuxB_def k)]
  exact ((((((measurable_pi_apply 3).const_mul 4).mul (measurable_pi_apply 4)).mul
    (measurable_pi_apply 2)).div (measurable_pi_apply 0)).sub
    ((measurable_pi_apply 4).pow_const 2)).add
    ((((measurable_pi_apply 0).pow_const 2).const_mul k).div measurable_cylSqrt)
private lemma ae_cylAuxA_ne_zero : ∀ᵐ u : Fin 5 → ℝ ∂volume, cylAuxA u ≠ 0 := by
  refine ae_ne_zero_of_ins3_quadratic cylAuxA measurable_cylAuxA ?_
  filter_upwards [ae_coord_ne_zero (n := 3) 2] with v hv2
  refine ⟨-2 * v 2, v 3 * v 0, 2 * (v 3) ^ 2 * v 2 / (v 0) ^ 2,
    mul_ne_zero (by norm_num) hv2, fun x ↦ ?_⟩
  obtain ⟨h0, _, h2, h3, h4⟩ := ins3_coords x v; rw [cylAuxA_def, h0, h2, h3, h4]; ring
private lemma ae_cylHamiltonian_ne_zero (k : ℝ) :
    ∀ᵐ u : Fin 5 → ℝ ∂volume, cylHamiltonian k u ≠ 0 := by
  refine ae_ne_zero_of_ins3_quadratic (cylHamiltonian k) (by
    rw [show cylHamiltonian k = fun u : Fin 5 → ℝ ↦ ((u 3) ^ 2 + (u 4) ^ 2 / (u 0) ^ 2) / 2 -
        k / cylSqrt u from
      funext fun u ↦ by rw [cylHamiltonian_def, cylSqrt_def, cylDenom_def]]
    exact ((((measurable_pi_apply 3).pow_const 2).add (((measurable_pi_apply 4).pow_const 2).div
      ((measurable_pi_apply 0).pow_const 2))).div_const 2).sub
      (measurable_const.div measurable_cylSqrt)) ?_
  refine Filter.Eventually.of_forall fun v ↦ ⟨1 / 2, 0,
    (v 3) ^ 2 / (v 0) ^ 2 / 2 - k / √((v 0) ^ 4 + 16 * (v 2) ^ 2), by norm_num, fun x ↦ ?_⟩
  obtain ⟨h0, _, h2, h3, h4⟩ := ins3_coords x v; rw [cylHamiltonian_def, h0, h2, h3, h4]; ring
private lemma ae_firstIntegralF1_ne_zero (k : ℝ) :
    ∀ᵐ u : Fin 5 → ℝ ∂volume, firstIntegralF1 k u ≠ 0 := by
  refine ae_ne_zero_of_ins3_quadratic (firstIntegralF1 k) (by
    rw [show firstIntegralF1 k = fun u ↦ cylAuxA u * Real.cos (2 * u 1) +
      cylAuxB k u * Real.sin (2 * u 1) from funext (firstIntegralF1_eq_aux k)]
    exact (measurable_cylAuxA.mul (Real.continuous_cos.measurable.comp
      ((measurable_pi_apply 1).const_mul 2))).add ((measurable_cylAuxB k).mul
      (Real.continuous_sin.measurable.comp ((measurable_pi_apply 1).const_mul 2)))) ?_
  filter_upwards [ae_coord_ne_zero (n := 3) 2, ae_trig_two_mul_ne_zero (n := 3) 1] with
    v hv2 ⟨hcos, _⟩
  refine ⟨-2 * v 2 * Real.cos (2 * v 1), v 3 * v 0 * Real.cos (2 * v 1) + 4 * v 3 * v 2 / v 0 *
    Real.sin (2 * v 1), 2 * (v 3) ^ 2 * v 2 / (v 0) ^ 2 * Real.cos (2 * v 1) + (-(v 3) ^ 2 +
      k * (v 0) ^ 2 / √((v 0) ^ 4 + 16 * (v 2) ^ 2)) * Real.sin (2 * v 1),
    mul_ne_zero (mul_ne_zero (by norm_num) hv2) hcos, fun x ↦ ?_⟩
  obtain ⟨h0, h1, h2, h3, h4⟩ := ins3_coords x v; rw [firstIntegralF1_def, h0, h1, h2, h3, h4]; ring
private lemma ae_firstIntegralF2_ne_zero (k : ℝ) :
    ∀ᵐ u : Fin 5 → ℝ ∂volume, firstIntegralF2 k u ≠ 0 := by
  refine ae_ne_zero_of_ins3_quadratic (firstIntegralF2 k) (by
    rw [show firstIntegralF2 k = fun u ↦ -cylAuxA u * Real.sin (2 * u 1) +
      cylAuxB k u * Real.cos (2 * u 1) from funext (firstIntegralF2_eq_aux k)]
    exact ((measurable_cylAuxA.neg).mul (Real.continuous_sin.measurable.comp
      ((measurable_pi_apply 1).const_mul 2))).add ((measurable_cylAuxB k).mul
      (Real.continuous_cos.measurable.comp ((measurable_pi_apply 1).const_mul 2)))) ?_
  filter_upwards [ae_coord_ne_zero (n := 3) 2, ae_trig_two_mul_ne_zero (n := 3) 1] with
    v hv2 ⟨_, hsin⟩
  refine ⟨2 * v 2 * Real.sin (2 * v 1), -(v 3 * v 0) * Real.sin (2 * v 1) + 4 * v 3 * v 2 / v 0 *
    Real.cos (2 * v 1), -(2 * (v 3) ^ 2 * v 2 / (v 0) ^ 2) * Real.sin (2 * v 1) + (-(v 3) ^ 2 +
      k * (v 0) ^ 2 / √((v 0) ^ 4 + 16 * (v 2) ^ 2)) * Real.cos (2 * v 1),
    mul_ne_zero (mul_ne_zero (by norm_num) hv2) hsin, fun x ↦ ?_⟩
  obtain ⟨h0, h1, h2, h3, h4⟩ := ins3_coords x v; rw [firstIntegralF2_def, h0, h1, h2, h3, h4]; ring
private lemma ae_firstIntegralF3_ne_zero (k : ℝ) :
    ∀ᵐ u : Fin 5 → ℝ ∂volume, firstIntegralF3 k u ≠ 0 := by
  refine ae_ne_zero_of_ins3_quadratic (firstIntegralF3 k) (by
    rw [show firstIntegralF3 k = fun u : Fin 5 → ℝ ↦ (2 * u 2 * u 3 - u 0 * u 4) ^ 2 +
        4 * (u 2) ^ 2 * ((u 4) ^ 2 / (u 0) ^ 2 + 2 * k / cylSqrt u) from
      funext fun u ↦ by rw [firstIntegralF3_def, cylSqrt_def, cylDenom_def]]
    exact (((((measurable_pi_apply 2).const_mul 2).mul (measurable_pi_apply 3)).sub
      ((measurable_pi_apply 0).mul (measurable_pi_apply 4))).pow_const 2).add
      ((((measurable_pi_apply 2).pow_const 2).const_mul 4).mul ((((measurable_pi_apply 4).pow_const
        2).div ((measurable_pi_apply 0).pow_const 2)).add
          (measurable_const.div measurable_cylSqrt)))) ?_
  filter_upwards [ae_coord_ne_zero (n := 3) 2] with v hv2
  refine ⟨4 * (v 2) ^ 2, -4 * v 0 * v 2 * v 3, (v 0 * v 3) ^ 2 +
      4 * (v 2) ^ 2 * ((v 3) ^ 2 / (v 0) ^ 2 + 2 * k / √((v 0) ^ 4 + 16 * (v 2) ^ 2)),
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hv2), fun x ↦ ?_⟩
  obtain ⟨h0, _, h2, h3, h4⟩ := ins3_coords x v; rw [firstIntegralF3_def, h0, h2, h3, h4]; ring

/-- Almost-everywhere functional independence of any three of `{cylHamiltonian k,
firstIntegralF1 k, firstIntegralF2 k, firstIntegralF3 k}`: for every injective
`ι : Fin 3 → Fin 4`, the three coordinate gradients are linearly independent for Lebesgue-a.e.
`u : Fin 5 → ℝ`. -/
theorem ae_linearIndependent_grad_any_three (k : ℝ) {ι : Fin 3 → Fin 4}
    (hι : Function.Injective ι) : ∀ᵐ u : Fin 5 → ℝ ∂volume,
      LinearIndependent ℝ (fun j : Fin 3 ↦ Dynamics.grad (fourIntegrals k (ι j)) u) := by
  have hae := ((ae_coord_ne_zero (n := 4) 0).and (ae_cylAuxA_ne_zero.and
    ((ae_cylHamiltonian_ne_zero k).and ((ae_firstIntegralF1_ne_zero k).and
      ((ae_firstIntegralF2_ne_zero k).and (ae_firstIntegralF3_ne_zero k))))))
  refine hae.mono fun u ⟨hu, hA, hH, hF1, hF2, hF3⟩ ↦ ?_
  have hrel : firstIntegralF1 k u • Dynamics.grad (fourIntegrals k 1) u +
      firstIntegralF2 k u • Dynamics.grad (fourIntegrals k 2) u =
      firstIntegralF3 k u • Dynamics.grad (fourIntegrals k 0) u +
        cylHamiltonian k u • Dynamics.grad (fourIntegrals k 3) u := by
    simpa only [fourIntegrals_zero, fourIntegrals_one, fourIntegrals_two, fourIntegrals_three] using
      firstIntegral_grad_relation k hu
  exact linearIndependent_three_transfer (fun i ↦ Dynamics.grad (fourIntegrals k i) u)
    hH hF1 hF2 hF3 hrel (linearIndependent_H_F1_F3_of_ne_zero k hu hA hF2) ι hι

private lemma inj3 {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := fun x y h ↦ by fin_cases x <;> fin_cases y <;> simp_all

private lemma ae_linearIndependent_triple_eq (k : ℝ) (T : Fin 3 → (Fin 5 → ℝ) → ℝ)
    (ι : Fin 3 → Fin 4) (hι : Function.Injective ι) (hT : ∀ j, T j = fourIntegrals k (ι j)) :
    ∀ᵐ u : Fin 5 → ℝ ∂volume, LinearIndependent ℝ (fun j : Fin 3 ↦ Dynamics.grad (T j) u) :=
  (ae_linearIndependent_grad_any_three k hι).mono fun u hu ↦ by simpa only [fun j ↦ hT j] using hu

/-- Almost-everywhere functional independence of `(H, F₁, F₂)`. -/
theorem ae_linearIndependent_grad_H_F1_F2 (k : ℝ) : ∀ᵐ u : Fin 5 → ℝ ∂volume, LinearIndependent ℝ
    (fun j : Fin 3 ↦ Dynamics.grad (![cylHamiltonian k, firstIntegralF1 k,
      firstIntegralF2 k] j) u) :=
  ae_linearIndependent_triple_eq k _ ![0, 1, 2] (inj3 (by decide) (by decide) (by decide))
    fun j ↦ by fin_cases j <;> rfl

/-- Almost-everywhere functional independence of `(H, F₁, F₃)`. -/
theorem ae_linearIndependent_grad_H_F1_F3 (k : ℝ) : ∀ᵐ u : Fin 5 → ℝ ∂volume, LinearIndependent ℝ
    (fun j : Fin 3 ↦ Dynamics.grad (![cylHamiltonian k, firstIntegralF1 k,
      firstIntegralF3 k] j) u) :=
  ae_linearIndependent_triple_eq k _ ![0, 1, 3] (inj3 (by decide) (by decide) (by decide))
    fun j ↦ by fin_cases j <;> rfl

/-- Almost-everywhere functional independence of `(H, F₂, F₃)`. -/
theorem ae_linearIndependent_grad_H_F2_F3 (k : ℝ) : ∀ᵐ u : Fin 5 → ℝ ∂volume, LinearIndependent ℝ
    (fun j : Fin 3 ↦ Dynamics.grad (![cylHamiltonian k, firstIntegralF2 k,
      firstIntegralF3 k] j) u) :=
  ae_linearIndependent_triple_eq k _ ![0, 2, 3] (inj3 (by decide) (by decide) (by decide))
    fun j ↦ by fin_cases j <;> rfl

/-- Almost-everywhere functional independence of `(F₁, F₂, F₃)`. -/
theorem ae_linearIndependent_grad_F1_F2_F3 (k : ℝ) : ∀ᵐ u : Fin 5 → ℝ ∂volume, LinearIndependent ℝ
    (fun j : Fin 3 ↦ Dynamics.grad (![firstIntegralF1 k, firstIntegralF2 k,
      firstIntegralF3 k] j) u) :=
  ae_linearIndependent_triple_eq k _ ![1, 2, 3] (inj3 (by decide) (by decide) (by decide))
    fun j ↦ by fin_cases j <;> rfl

end FunctionalIndependence

end HeisenbergKepler

end Papers.arxiv_2311_15746
