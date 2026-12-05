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

public import Papers.arxiv_2311_15746.FirstIntegralsPDE
public import Papers.arxiv_2311_15746.KeplerBoundedness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Heisenberg Kepler System: Conservation and Smoothness of Quadratic First Integrals

Formalization of differentiability, Lie-derivative annihilation, and trajectory conservation of
the three quadratic first integrals $F_1, F_2, F_3$ in cylindrical coordinates, together with
their global Cartesian expressions `cartFirstIntegralF1`, `cartFirstIntegralF2`,
`cartFirstIntegralF3` (smooth away from the origin, including along the vertical axis
`x = y = 0, z ≠ 0`), cylindrical-to-Cartesian compatibility, the Cartesian algebraic syzygy
$F_1^2 + F_2^2 = 2 H F_3 + k^2$, and Cartesian trajectory conservation.

## Main declarations

- **Auxiliary cylindrical forms**: `HeisenbergKepler.cylDenom`, `HeisenbergKepler.cylSqrt`,
  `HeisenbergKepler.cylDenom_pos`, `HeisenbergKepler.cylAuxA`, `HeisenbergKepler.cylAuxB`,
  `HeisenbergKepler.firstIntegralF1_eq_aux`, `HeisenbergKepler.firstIntegralF2_eq_aux`.
- **Cylindrical quadratic integrals**: `HeisenbergKepler.differentiableAt_firstIntegralF1`,
  `HeisenbergKepler.differentiableAt_firstIntegralF2`,
  `HeisenbergKepler.differentiableAt_firstIntegralF3`,
  `HeisenbergKepler.keplerIntegralLieDeriv_firstIntegralF1`,
  `HeisenbergKepler.keplerIntegralLieDeriv_firstIntegralF2`,
  `HeisenbergKepler.keplerIntegralLieDeriv_firstIntegralF3`,
  `HeisenbergKepler.firstIntegralF1_const_on_trajectory`,
  `HeisenbergKepler.firstIntegralF2_const_on_trajectory`,
  `HeisenbergKepler.firstIntegralF3_const_on_trajectory`.
- **Global Cartesian quadratic integrals**: `HeisenbergKepler.cartFirstIntegralF1`,
  `HeisenbergKepler.cartFirstIntegralF2`, `HeisenbergKepler.cartFirstIntegralF3`,
  `HeisenbergKepler.cartFirstIntegralF1_cylToCart`,
  `HeisenbergKepler.cartFirstIntegralF2_cylToCart`,
  `HeisenbergKepler.cartFirstIntegralF3_cylToCart`,
  `HeisenbergKepler.cartFirstIntegralF1_sq_add_cartFirstIntegralF2_sq`,
  `HeisenbergKepler.differentiableAt_cartFirstIntegralF1`,
  `HeisenbergKepler.differentiableAt_cartFirstIntegralF2`,
  `HeisenbergKepler.differentiableAt_cartFirstIntegralF3`,
  `HeisenbergKepler.fderiv_cartFirstIntegralF1_cartKeplerField`,
  `HeisenbergKepler.fderiv_cartFirstIntegralF2_cartKeplerField`,
  `HeisenbergKepler.fderiv_cartFirstIntegralF3_cartKeplerField`,
  `HeisenbergKepler.cartFirstIntegralF1_const_on_trajectory`,
  `HeisenbergKepler.cartFirstIntegralF2_const_on_trajectory`,
  `HeisenbergKepler.cartFirstIntegralF3_const_on_trajectory`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`):
- `\label{PropSecondOrder}` & `\label{EqIntegralRelation}`: `differentiableAt_firstIntegralF1`,
  `differentiableAt_firstIntegralF2`, `differentiableAt_firstIntegralF3`,
  `keplerIntegralLieDeriv_firstIntegralF1`, `keplerIntegralLieDeriv_firstIntegralF2`,
  `keplerIntegralLieDeriv_firstIntegralF3`, `firstIntegralF1_const_on_trajectory`,
  `firstIntegralF2_const_on_trajectory`, `firstIntegralF3_const_on_trajectory`,
  `cartFirstIntegralF1`, `cartFirstIntegralF2`, `cartFirstIntegralF3`,
  `cartFirstIntegralF1_cylToCart`, `cartFirstIntegralF2_cylToCart`,
  `cartFirstIntegralF3_cylToCart`, `cartFirstIntegralF1_sq_add_cartFirstIntegralF2_sq`,
  `fderiv_cartFirstIntegralF1_cartKeplerField`, `fderiv_cartFirstIntegralF2_cartKeplerField`,
  `fderiv_cartFirstIntegralF3_cartKeplerField`, `cartFirstIntegralF1_const_on_trajectory`,
  `cartFirstIntegralF2_const_on_trajectory`, `cartFirstIntegralF3_const_on_trajectory`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_15746

open Set

namespace HeisenbergKepler

/-! ### Private Calculus Helpers -/

section Helpers

private lemma fderiv_apply_eq_of_hasDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x v : E} {d : F}
    (hf : DifferentiableAt ℝ f x) (hd : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) d 0) :
    fderiv ℝ f x v = d := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  exact ((by simpa using hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v)
    ).comp_hasDerivAt (0 : ℝ) hline).unique hd

private lemma differentiableAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hx : g x ≠ 0) : DifferentiableAt ℝ (fun y ↦ f y / g y) x := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hx)

private lemma hasDerivAt_coord_add_smul {n : ℕ} (u v : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun t : ℝ ↦ (u + t • v) j) (v j) 0 := by
  rw [show (fun t : ℝ ↦ (u + t • v) j) = fun t : ℝ ↦ u j + t * v j from
    funext fun t ↦ by simp [smul_eq_mul]]
  simpa using (hasDerivAt_const (0 : ℝ) (u j)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (v j))

private lemma differentiableAt_fin5 (u : Fin 5 → ℝ) (i : Fin 5) :
    DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ w i) u :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i).differentiableAt

private lemma is_const_on_isPreconnected_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) (hf : ∀ t ∈ s, HasDerivWithinAt f 0 s t) {t₀ t : ℝ} (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) : f t = f t₀ := by
  have hord := isPreconnected_iff_ordConnected.mp hs
  have hcont : ContinuousOn f s := fun x hx ↦ (hf x hx).continuousWithinAt
  have hseg : ∀ a b, a ∈ s → b ∈ s → a < b → f b = f a := fun a b ha hb hab ↦ by
    have hsub : Icc a b ⊆ s := hord.out ha hb
    refine constant_of_has_deriv_right_zero (hcont.mono hsub) (fun x hx ↦ ?_) b
      (right_mem_Icc.mpr hab.le)
    exact ((hf x (hsub (mem_Icc_of_Ico hx))).mono hsub).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)
  rcases lt_trichotomy t₀ t with hlt | rfl | hgt
  · exact hseg t₀ t ht₀ ht hlt
  · rfl
  · exact (hseg t t₀ ht ht₀ hgt).symm

end Helpers

/-! ### 3. Conservation and Cartesian Smoothness of Quadratic First Integrals -/

section QuadraticFirstIntegrals

/-- Cylindrical Korányi-norm fourth-power denominator `r^4 + 16 z^2` on phase space `Fin 5 → ℝ`. -/
noncomputable def cylDenom (u : Fin 5 → ℝ) : ℝ := (u 0) ^ 4 + 16 * (u 2) ^ 2

lemma cylDenom_def (u : Fin 5 → ℝ) : cylDenom u = (u 0) ^ 4 + 16 * (u 2) ^ 2 := rfl

/-- Cylindrical Korányi-norm square root `√(r^4 + 16 z^2)` on phase space `Fin 5 → ℝ`. -/
noncomputable def cylSqrt (u : Fin 5 → ℝ) : ℝ := √(cylDenom u)

lemma cylSqrt_def (u : Fin 5 → ℝ) : cylSqrt u = √(cylDenom u) := rfl

/-- Positivity of `cylDenom u` whenever `u 0 ≠ 0`. -/
lemma cylDenom_pos {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) : 0 < cylDenom u := by
  dsimp only [cylDenom]; positivity

/-- Coefficient `p_R p_S r - 2 p_R^2 z + 2 p_S^2 z / r^2` multiplying `cos(2θ)` in `F₁` and
`-sin(2θ)` in `F₂`. -/
noncomputable def cylAuxA (u : Fin 5 → ℝ) : ℝ :=
  u 3 * u 4 * u 0 - 2 * (u 3) ^ 2 * u 2 + 2 * (u 4) ^ 2 * u 2 / (u 0) ^ 2

lemma cylAuxA_def (u : Fin 5 → ℝ) :
    cylAuxA u = u 3 * u 4 * u 0 - 2 * (u 3) ^ 2 * u 2 + 2 * (u 4) ^ 2 * u 2 / (u 0) ^ 2 := rfl

/-- Coefficient `4 p_R p_S z / r - p_S^2 + k r^2 / √(r^4 + 16 z^2)` multiplying `sin(2θ)` in `F₁`
and `cos(2θ)` in `F₂`. -/
noncomputable def cylAuxB (k : ℝ) (u : Fin 5 → ℝ) : ℝ :=
  4 * u 3 * u 4 * u 2 / u 0 - (u 4) ^ 2 + k * (u 0) ^ 2 / cylSqrt u

lemma cylAuxB_def (k : ℝ) (u : Fin 5 → ℝ) :
    cylAuxB k u = 4 * u 3 * u 4 * u 2 / u 0 - (u 4) ^ 2 + k * (u 0) ^ 2 / cylSqrt u := rfl

/-- Decomposition of `firstIntegralF1 k u` in terms of `cylAuxA u` and `cylAuxB k u`. -/
lemma firstIntegralF1_eq_aux (k : ℝ) (u : Fin 5 → ℝ) :
    firstIntegralF1 k u = cylAuxA u * Real.cos (2 * u 1) + cylAuxB k u * Real.sin (2 * u 1) := by
  rw [firstIntegralF1_def, cylAuxA_def, cylAuxB_def, cylSqrt_def, cylDenom_def]

/-- Decomposition of `firstIntegralF2 k u` in terms of `cylAuxA u` and `cylAuxB k u`. -/
lemma firstIntegralF2_eq_aux (k : ℝ) (u : Fin 5 → ℝ) :
    firstIntegralF2 k u = -cylAuxA u * Real.sin (2 * u 1) + cylAuxB k u * Real.cos (2 * u 1) := by
  rw [firstIntegralF2_def, cylAuxA_def, cylAuxB_def, cylSqrt_def, cylDenom_def]

private noncomputable def cartDenom (q : Fin 5 → ℝ) : ℝ :=
  ((q 0) ^ 2 + (q 1) ^ 2) ^ 2 + 16 * (q 2) ^ 2
private noncomputable def cartSqrt (q : Fin 5 → ℝ) : ℝ := √(cartDenom q)

private lemma cartDenom_pos {q : Fin 5 → ℝ} (hq : cartPos q ≠ 0) : 0 < cartDenom q := by
  dsimp only [cartDenom]; by_contra hle; push Not at hle
  have hsq1 : 0 ≤ ((q 0) ^ 2 + (q 1) ^ 2) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ 16 * (q 2) ^ 2 := by positivity
  have h1 : ((q 0) ^ 2 + (q 1) ^ 2) ^ 2 = 0 := by linarith
  have h2 : (q 2) ^ 2 = 0 := by linarith
  have hxy : (q 0) ^ 2 + (q 1) ^ 2 = 0 := sq_eq_zero_iff.mp h1
  apply hq; rw [cartPos_apply]
  exact Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 1)]))
    (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 0)])) (sq_eq_zero_iff.mp h2))
private lemma cylSqrt_sq {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) : cylSqrt u ^ 2 = cylDenom u :=
  Real.sq_sqrt (cylDenom_pos hu).le
private lemma cylSqrt_cube {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    cylSqrt u ^ 3 = cylSqrt u * cylDenom u := by rw [pow_succ', cylSqrt_sq hu]
private lemma cartSqrt_sq {q : Fin 5 → ℝ} (hq : cartPos q ≠ 0) : cartSqrt q ^ 2 = cartDenom q :=
  Real.sq_sqrt (cartDenom_pos hq).le
private lemma cylKeplerField_three_eq (k : ℝ) (u : Fin 5 → ℝ) : cylKeplerField k u 3 =
    (u 4) ^ 2 / (u 0) ^ 3 - 2 * k * (u 0) ^ 3 / (cylDenom u * cylSqrt u) :=
  cylKeplerField_three k u
private lemma cylKeplerField_four_eq (k : ℝ) (u : Fin 5 → ℝ) : cylKeplerField k u 4 =
    -8 * k * (u 0) ^ 2 * u 2 / (cylDenom u * cylSqrt u) := cylKeplerField_four k u
private lemma cartKeplerField_three_eq (k : ℝ) (q : Fin 5 → ℝ) : cartKeplerField k q 3 =
    (8 * k * q 1 * q 2 - 2 * k * q 0 * ((q 0) ^ 2 + (q 1) ^ 2)) / (cartDenom q * cartSqrt q) :=
  cartKeplerField_three k q
private lemma cartKeplerField_four_eq (k : ℝ) (q : Fin 5 → ℝ) : cartKeplerField k q 4 =
    -(2 * k * q 1 * ((q 0) ^ 2 + (q 1) ^ 2) + 8 * k * q 0 * q 2) / (cartDenom q * cartSqrt q) :=
  cartKeplerField_four k q
private lemma differentiableAt_cylSqrt {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    DifferentiableAt ℝ cylSqrt u := (((differentiableAt_fin5 u 0).fun_pow 4).fun_add
  (((differentiableAt_fin5 u 2).fun_pow 2).const_mul 16)).sqrt (cylDenom_pos hu).ne'
private lemma differentiableAt_cartSqrt {q : Fin 5 → ℝ} (hq : cartPos q ≠ 0) :
    DifferentiableAt ℝ cartSqrt q := (((((differentiableAt_fin5 q 0).fun_pow 2).fun_add
  ((differentiableAt_fin5 q 1).fun_pow 2)).fun_pow 2).fun_add
  (((differentiableAt_fin5 q 2).fun_pow 2).const_mul 16)).sqrt (cartDenom_pos hq).ne'
private lemma hasDerivAt_cylSqrt_line {u : Fin 5 → ℝ} (v : Fin 5 → ℝ) (hu : u 0 ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ cylSqrt (u + t • v))
      ((2 * (u 0) ^ 3 * v 0 + 16 * u 2 * v 2) / cylSqrt u) 0 := by
  have h0 := hasDerivAt_coord_add_smul u v 0; have h2 := hasDerivAt_coord_add_smul u v 2
  have hd : HasDerivAt (fun t : ℝ ↦ cylDenom (u + t • v))
      (4 * (u 0) ^ 3 * v 0 + 32 * u 2 * v 2) 0 := by
    refine ((h0.fun_pow 4).fun_add ((h2.fun_pow 2).const_mul 16)).congr_deriv ?_
    simp only [zero_smul, add_zero, Nat.reduceSub, pow_succ, pow_zero]; ring
  refine (hd.sqrt (by simpa using (cylDenom_pos hu).ne')).congr_deriv ?_
  simp only [zero_smul, add_zero, cylSqrt]; ring
private lemma hasDerivAt_cartSqrt_line {q : Fin 5 → ℝ} (v : Fin 5 → ℝ) (hq : cartPos q ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ cartSqrt (q + t • v)) ((2 * ((q 0) ^ 2 + (q 1) ^ 2) *
      (q 0 * v 0 + q 1 * v 1) + 16 * q 2 * v 2) / cartSqrt q) 0 := by
  have h0 := hasDerivAt_coord_add_smul q v 0; have h1 := hasDerivAt_coord_add_smul q v 1
  have h2 := hasDerivAt_coord_add_smul q v 2
  have hd : HasDerivAt (fun t : ℝ ↦ cartDenom (q + t • v))
      (4 * ((q 0) ^ 2 + (q 1) ^ 2) * (q 0 * v 0 + q 1 * v 1) + 32 * q 2 * v 2) 0 := by
    refine ((((h0.fun_pow 2).fun_add (h1.fun_pow 2)).fun_pow 2).fun_add
      ((h2.fun_pow 2).const_mul 16)).congr_deriv ?_
    simp only [zero_smul, add_zero, Nat.reduceSub, pow_one]; ring
  refine (hd.sqrt (by simpa using (cartDenom_pos hq).ne')).congr_deriv ?_
  simp only [zero_smul, add_zero, cartSqrt]; ring

private lemma differentiableAt_cylAuxA {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    DifferentiableAt ℝ cylAuxA u := by
  have h0 := differentiableAt_fin5 u 0; have h2 := differentiableAt_fin5 u 2
  have h3 := differentiableAt_fin5 u 3; have h4 := differentiableAt_fin5 u 4
  exact (((h3.fun_mul h4).fun_mul h0).fun_sub (((h3.fun_pow 2).const_mul 2).fun_mul h2)).fun_add
    (differentiableAt_fun_div (((h4.fun_pow 2).const_mul 2).fun_mul h2) (h0.fun_pow 2)
      (pow_ne_zero 2 hu))
private lemma differentiableAt_cylAuxB (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    DifferentiableAt ℝ (cylAuxB k) u := by
  have h0 := differentiableAt_fin5 u 0; have h2 := differentiableAt_fin5 u 2
  have h3 := differentiableAt_fin5 u 3; have h4 := differentiableAt_fin5 u 4
  exact ((differentiableAt_fun_div (((h3.const_mul 4).fun_mul h4).fun_mul h2) h0 hu).fun_sub
    (h4.fun_pow 2)).fun_add (differentiableAt_fun_div ((h0.fun_pow 2).const_mul k)
      (differentiableAt_cylSqrt hu) (Real.sqrt_ne_zero'.mpr (cylDenom_pos hu)))

/-- `firstIntegralF1 k` is differentiable at every cylindrical state `u` with `u 0 ≠ 0`. -/
theorem differentiableAt_firstIntegralF1 (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    DifferentiableAt ℝ (firstIntegralF1 k) u := by
  rw [show firstIntegralF1 k = fun w ↦ cylAuxA w * Real.cos (2 * w 1) +
    cylAuxB k w * Real.sin (2 * w 1) from funext (firstIntegralF1_eq_aux k)]
  have h1 := (differentiableAt_fin5 u 1).const_mul 2
  exact ((differentiableAt_cylAuxA hu).fun_mul (Real.differentiableAt_cos.comp u h1)).fun_add
    ((differentiableAt_cylAuxB k hu).fun_mul (Real.differentiableAt_sin.comp u h1))

/-- `firstIntegralF2 k` is differentiable at every cylindrical state `u` with `u 0 ≠ 0`. -/
theorem differentiableAt_firstIntegralF2 (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    DifferentiableAt ℝ (firstIntegralF2 k) u := by
  rw [show firstIntegralF2 k = fun w ↦ -cylAuxA w * Real.sin (2 * w 1) +
    cylAuxB k w * Real.cos (2 * w 1) from funext (firstIntegralF2_eq_aux k)]
  have h1 := (differentiableAt_fin5 u 1).const_mul 2
  exact ((differentiableAt_cylAuxA hu).neg.fun_mul (Real.differentiableAt_sin.comp u h1)).fun_add
    ((differentiableAt_cylAuxB k hu).fun_mul (Real.differentiableAt_cos.comp u h1))

/-- `firstIntegralF3 k` is differentiable at every cylindrical state `u` with `u 0 ≠ 0`. -/
theorem differentiableAt_firstIntegralF3 (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    DifferentiableAt ℝ (firstIntegralF3 k) u := by
  rw [show firstIntegralF3 k = fun w : Fin 5 → ℝ ↦ (2 * w 2 * w 3 - w 0 * w 4) ^ 2 +
    4 * (w 2) ^ 2 * ((w 4) ^ 2 / (w 0) ^ 2 + 2 * k / cylSqrt w) from funext (firstIntegralF3_def k)]
  have h0 := differentiableAt_fin5 u 0; have h2 := differentiableAt_fin5 u 2
  have h3 := differentiableAt_fin5 u 3; have h4 := differentiableAt_fin5 u 4
  exact ((((h2.const_mul 2).fun_mul h3).fun_sub (h0.fun_mul h4)).fun_pow 2).fun_add
    (((h2.fun_pow 2).const_mul 4).fun_mul ((differentiableAt_fun_div (h4.fun_pow 2)
      (h0.fun_pow 2) (pow_ne_zero 2 hu)).fun_add (differentiableAt_fun_div
        (differentiableAt_const (2 * k)) (differentiableAt_cylSqrt hu)
        (Real.sqrt_ne_zero'.mpr (cylDenom_pos hu)))))

private lemma hasDerivAt_cylAuxA_field (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ cylAuxA (u + t • cylKeplerField k u))
      (-2 * (u 4 / (u 0) ^ 2) * cylAuxB k u) 0 := by
  set v := cylKeplerField k u
  have h0 := hasDerivAt_coord_add_smul u v 0; have h2 := hasDerivAt_coord_add_smul u v 2
  have h3 := hasDerivAt_coord_add_smul u v 3; have h4 := hasDerivAt_coord_add_smul u v 4
  refine ((((h3.fun_mul h4).fun_mul h0).fun_sub (((h3.fun_pow 2).const_mul 2).fun_mul h2)).fun_add
    ((((h4.fun_pow 2).const_mul 2).fun_mul h2).fun_div (h0.fun_pow 2)
      (by simpa using pow_ne_zero 2 hu))).congr_deriv ?_
  have hpos := cylDenom_pos hu; have hsne : cylSqrt u ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  simp only [zero_smul, add_zero, v, cylKeplerField_zero, cylKeplerField_two,
    cylKeplerField_three_eq, cylKeplerField_four_eq, cylAuxB, Nat.reduceSub, pow_one,
    Nat.cast_ofNat]
  field_simp [hu, hpos.ne', hsne]; dsimp only [cylDenom]; ring

private lemma hasDerivAt_cylAuxB_field (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ cylAuxB k (u + t • cylKeplerField k u))
      (2 * (u 4 / (u 0) ^ 2) * cylAuxA u) 0 := by
  set v := cylKeplerField k u
  have h0 := hasDerivAt_coord_add_smul u v 0; have h2 := hasDerivAt_coord_add_smul u v 2
  have h3 := hasDerivAt_coord_add_smul u v 3; have h4 := hasDerivAt_coord_add_smul u v 4
  have hpos := cylDenom_pos hu; have hsne : cylSqrt u ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  refine (((((h3.const_mul 4).fun_mul h4).fun_mul h2).fun_div h0 (by simpa using hu)).fun_sub
    (h4.fun_pow 2) |>.fun_add (((h0.fun_pow 2).const_mul k).fun_div (hasDerivAt_cylSqrt_line v hu)
      (by simpa using hsne))).congr_deriv ?_
  simp only [zero_smul, add_zero, v, cylKeplerField_zero, cylKeplerField_two,
    cylKeplerField_three_eq, cylKeplerField_four_eq, cylAuxA, Nat.reduceSub, pow_one,
    Nat.cast_ofNat]
  field_simp [hu, hpos.ne', hsne]; rw [cylSqrt_cube hu, cylSqrt_sq hu]; dsimp only [cylDenom]; ring

/-- `firstIntegralF1 k` has vanishing Lie derivative along `cylKeplerField k` on `{u | u 0 ≠ 0}`. -/
theorem keplerIntegralLieDeriv_firstIntegralF1 (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    keplerIntegralLieDeriv k (firstIntegralF1 k) u = 0 := by
  rw [keplerIntegralLieDeriv_apply]
  refine fderiv_apply_eq_of_hasDerivAt (differentiableAt_firstIntegralF1 k hu) ?_
  rw [show (fun t : ℝ ↦ firstIntegralF1 k (u + t • cylKeplerField k u)) = fun t : ℝ ↦
    cylAuxA (u + t • cylKeplerField k u) * Real.cos (2 * (u + t • cylKeplerField k u) 1) +
      cylAuxB k (u + t • cylKeplerField k u) * Real.sin (2 * (u + t • cylKeplerField k u) 1)
    from funext fun t ↦ firstIntegralF1_eq_aux k _]
  have h1 := (hasDerivAt_coord_add_smul u (cylKeplerField k u) 1).const_mul 2
  refine (((hasDerivAt_cylAuxA_field k hu).fun_mul h1.cos).fun_add
    ((hasDerivAt_cylAuxB_field k hu).fun_mul h1.sin)).congr_deriv ?_
  simp only [zero_smul, add_zero, cylKeplerField_one]; ring

/-- `firstIntegralF2 k` has vanishing Lie derivative along `cylKeplerField k` on `{u | u 0 ≠ 0}`. -/
theorem keplerIntegralLieDeriv_firstIntegralF2 (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    keplerIntegralLieDeriv k (firstIntegralF2 k) u = 0 := by
  rw [keplerIntegralLieDeriv_apply]
  refine fderiv_apply_eq_of_hasDerivAt (differentiableAt_firstIntegralF2 k hu) ?_
  rw [show (fun t : ℝ ↦ firstIntegralF2 k (u + t • cylKeplerField k u)) = fun t : ℝ ↦
    -(cylAuxA (u + t • cylKeplerField k u)) * Real.sin (2 * (u + t • cylKeplerField k u) 1) +
      cylAuxB k (u + t • cylKeplerField k u) * Real.cos (2 * (u + t • cylKeplerField k u) 1)
    from funext fun t ↦ by rw [firstIntegralF2_eq_aux]]
  have h1 := (hasDerivAt_coord_add_smul u (cylKeplerField k u) 1).const_mul 2
  refine (((hasDerivAt_cylAuxA_field k hu).neg.fun_mul h1.sin).fun_add
    ((hasDerivAt_cylAuxB_field k hu).fun_mul h1.cos)).congr_deriv ?_
  simp only [zero_smul, add_zero, Pi.neg_apply, cylKeplerField_one]; ring

/-- `firstIntegralF3 k` has vanishing Lie derivative along `cylKeplerField k` on `{u | u 0 ≠ 0}`. -/
theorem keplerIntegralLieDeriv_firstIntegralF3 (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    keplerIntegralLieDeriv k (firstIntegralF3 k) u = 0 := by
  rw [keplerIntegralLieDeriv_apply]
  refine fderiv_apply_eq_of_hasDerivAt (differentiableAt_firstIntegralF3 k hu) ?_
  set v := cylKeplerField k u
  rw [show (fun t : ℝ ↦ firstIntegralF3 k (u + t • v)) = fun t : ℝ ↦
    (2 * (u + t • v) 2 * (u + t • v) 3 - (u + t • v) 0 * (u + t • v) 4) ^ 2 +
      4 * ((u + t • v) 2) ^ 2 *
        (((u + t • v) 4) ^ 2 / ((u + t • v) 0) ^ 2 + 2 * k / cylSqrt (u + t • v))
    from funext fun t ↦ firstIntegralF3_def k _]
  have hpos := cylDenom_pos hu; have hsne : cylSqrt u ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have h0 := hasDerivAt_coord_add_smul u v 0; have h2 := hasDerivAt_coord_add_smul u v 2
  have h3 := hasDerivAt_coord_add_smul u v 3; have h4 := hasDerivAt_coord_add_smul u v 4
  have hterm1 := (((h2.const_mul 2).fun_mul h3).fun_sub (h0.fun_mul h4)).fun_pow 2
  have hfrac := (h4.fun_pow 2).fun_div (h0.fun_pow 2) (by simpa using pow_ne_zero 2 hu)
  have hpot := (hasDerivAt_const (0 : ℝ) (2 * k)).fun_div (hasDerivAt_cylSqrt_line v hu)
    (by simpa using hsne)
  refine (hterm1.fun_add (((h2.fun_pow 2).const_mul 4).fun_mul (hfrac.fun_add hpot))).congr_deriv ?_
  simp only [zero_smul, add_zero, v, cylKeplerField_zero, cylKeplerField_two,
    cylKeplerField_three_eq, cylKeplerField_four_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp [hu, hpos.ne', hsne]; rw [cylSqrt_sq hu]; dsimp only [cylDenom]; ring

private lemma cyl_const_on_trajectory {F : (Fin 5 → ℝ) → ℝ} (k : ℝ)
    (hFd : ∀ {u : Fin 5 → ℝ}, u 0 ≠ 0 → DifferentiableAt ℝ F u)
    (hF0 : ∀ {u : Fin 5 → ℝ}, u 0 ≠ 0 → keplerIntegralLieDeriv k F u = 0)
    {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cylKeplerField k (γ t)) s t)
    (hr : ∀ t ∈ s, γ t 0 ≠ 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    F (γ t) = F (γ t₀) :=
  const_on_trajectory_of_keplerIntegralLieDeriv_eq_zero k
    (fun _ hu ↦ (hFd hu).differentiableWithinAt) (fun _ hu ↦ hF0 hu) hs hγ hr ht₀ ht

/-- Conservation of `firstIntegralF1 k` along any cylindrical Kepler trajectory on a preconnected
set `s` avoiding `r = 0`. -/
theorem firstIntegralF1_const_on_trajectory (k : ℝ) {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cylKeplerField k (γ t)) s t)
    (hr : ∀ t ∈ s, γ t 0 ≠ 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    firstIntegralF1 k (γ t) = firstIntegralF1 k (γ t₀) := cyl_const_on_trajectory k
  (differentiableAt_firstIntegralF1 k) (keplerIntegralLieDeriv_firstIntegralF1 k) hs hγ hr ht₀ ht

/-- Conservation of `firstIntegralF2 k` along any cylindrical Kepler trajectory on a preconnected
set `s` avoiding `r = 0`. -/
theorem firstIntegralF2_const_on_trajectory (k : ℝ) {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cylKeplerField k (γ t)) s t)
    (hr : ∀ t ∈ s, γ t 0 ≠ 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    firstIntegralF2 k (γ t) = firstIntegralF2 k (γ t₀) := cyl_const_on_trajectory k
  (differentiableAt_firstIntegralF2 k) (keplerIntegralLieDeriv_firstIntegralF2 k) hs hγ hr ht₀ ht

/-- Conservation of `firstIntegralF3 k` along any cylindrical Kepler trajectory on a preconnected
set `s` avoiding `r = 0`. -/
theorem firstIntegralF3_const_on_trajectory (k : ℝ) {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cylKeplerField k (γ t)) s t)
    (hr : ∀ t ∈ s, γ t 0 ≠ 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    firstIntegralF3 k (γ t) = firstIntegralF3 k (γ t₀) := cyl_const_on_trajectory k
  (differentiableAt_firstIntegralF3 k) (keplerIntegralLieDeriv_firstIntegralF3 k) hs hγ hr ht₀ ht

/-- Global Cartesian representation of the first quadratic integral `F₁`, smooth on
`{q | cartPos q ≠ 0}` (including along the vertical axis `x = y = 0, z ≠ 0`). -/
noncomputable def cartFirstIntegralF1 (k : ℝ) (q : Fin 5 → ℝ) : ℝ :=
  -2 * q 2 * ((q 3) ^ 2 - (q 4) ^ 2) + (q 0 * q 4 - q 1 * q 3) * (q 0 * q 3 - q 1 * q 4) +
    2 * k * q 0 * q 1 / √(((q 0) ^ 2 + (q 1) ^ 2) ^ 2 + 16 * (q 2) ^ 2)
lemma cartFirstIntegralF1_def (k : ℝ) (q : Fin 5 → ℝ) : cartFirstIntegralF1 k q =
    -2 * q 2 * ((q 3) ^ 2 - (q 4) ^ 2) + (q 0 * q 4 - q 1 * q 3) * (q 0 * q 3 - q 1 * q 4) +
      2 * k * q 0 * q 1 / √(((q 0) ^ 2 + (q 1) ^ 2) ^ 2 + 16 * (q 2) ^ 2) := rfl

/-- Global Cartesian representation of the second quadratic integral `F₂`, smooth on
`{q | cartPos q ≠ 0}` (including along the vertical axis `x = y = 0, z ≠ 0`). -/
noncomputable def cartFirstIntegralF2 (k : ℝ) (q : Fin 5 → ℝ) : ℝ :=
  4 * q 2 * q 3 * q 4 - (q 0 * q 4 - q 1 * q 3) * (q 0 * q 4 + q 1 * q 3) +
    k * ((q 0) ^ 2 - (q 1) ^ 2) / √(((q 0) ^ 2 + (q 1) ^ 2) ^ 2 + 16 * (q 2) ^ 2)
lemma cartFirstIntegralF2_def (k : ℝ) (q : Fin 5 → ℝ) : cartFirstIntegralF2 k q =
    4 * q 2 * q 3 * q 4 - (q 0 * q 4 - q 1 * q 3) * (q 0 * q 4 + q 1 * q 3) +
      k * ((q 0) ^ 2 - (q 1) ^ 2) / √(((q 0) ^ 2 + (q 1) ^ 2) ^ 2 + 16 * (q 2) ^ 2) := rfl

/-- Global Cartesian representation of the third quadratic integral `F₃`, smooth on
`{q | cartPos q ≠ 0}` (including along the vertical axis `x = y = 0, z ≠ 0`). -/
noncomputable def cartFirstIntegralF3 (k : ℝ) (q : Fin 5 → ℝ) : ℝ :=
  4 * (q 2) ^ 2 * ((q 3) ^ 2 + (q 4) ^ 2) - 4 * q 2 * (q 0 * q 3 + q 1 * q 4) *
    (q 0 * q 4 - q 1 * q 3) + ((q 0) ^ 2 + (q 1) ^ 2) * (q 0 * q 4 - q 1 * q 3) ^ 2 +
    8 * k * (q 2) ^ 2 / √(((q 0) ^ 2 + (q 1) ^ 2) ^ 2 + 16 * (q 2) ^ 2)
lemma cartFirstIntegralF3_def (k : ℝ) (q : Fin 5 → ℝ) : cartFirstIntegralF3 k q =
    4 * (q 2) ^ 2 * ((q 3) ^ 2 + (q 4) ^ 2) - 4 * q 2 * (q 0 * q 3 + q 1 * q 4) *
      (q 0 * q 4 - q 1 * q 3) + ((q 0) ^ 2 + (q 1) ^ 2) * (q 0 * q 4 - q 1 * q 3) ^ 2 +
      8 * k * (q 2) ^ 2 / √(((q 0) ^ 2 + (q 1) ^ 2) ^ 2 + 16 * (q 2) ^ 2) := rfl

private lemma cylToCart_coord_identities {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    (cylToCart u 0) ^ 2 + (cylToCart u 1) ^ 2 = (u 0) ^ 2 ∧
      cylToCart u 0 * cylToCart u 4 - cylToCart u 1 * cylToCart u 3 = u 4 ∧
      cylToCart u 0 * cylToCart u 3 + cylToCart u 1 * cylToCart u 4 = u 0 * u 3 ∧
      cylToCart u 0 * cylToCart u 3 - cylToCart u 1 * cylToCart u 4 =
        u 0 * u 3 * Real.cos (2 * u 1) - u 4 * Real.sin (2 * u 1) ∧
      cylToCart u 0 * cylToCart u 4 + cylToCart u 1 * cylToCart u 3 =
        u 0 * u 3 * Real.sin (2 * u 1) + u 4 * Real.cos (2 * u 1) ∧
      (cylToCart u 3) ^ 2 - (cylToCart u 4) ^ 2 = ((u 3) ^ 2 - (u 4) ^ 2 / (u 0) ^ 2) *
        Real.cos (2 * u 1) - (2 * u 3 * u 4 / u 0) * Real.sin (2 * u 1) ∧
      2 * cylToCart u 3 * cylToCart u 4 = ((u 3) ^ 2 - (u 4) ^ 2 / (u 0) ^ 2) *
        Real.sin (2 * u 1) + (2 * u 3 * u 4 / u 0) * Real.cos (2 * u 1) ∧
      (cylToCart u 3) ^ 2 + (cylToCart u 4) ^ 2 = (u 3) ^ 2 + (u 4) ^ 2 / (u 0) ^ 2 ∧
      2 * cylToCart u 0 * cylToCart u 1 = (u 0) ^ 2 * Real.sin (2 * u 1) ∧
      (cylToCart u 0) ^ 2 - (cylToCart u 1) ^ 2 = (u 0) ^ 2 * Real.cos (2 * u 1) := by
  have hcs := Real.cos_sq_add_sin_sq (u 1)
  have hcos2 : Real.cos (2 * u 1) = Real.cos (u 1) ^ 2 - Real.sin (u 1) ^ 2 := by
    rw [Real.cos_two_mul]; linear_combination hcs
  have hsin2 := Real.sin_two_mul (u 1)
  simp only [cylToCart_zero, cylToCart_one, cylToCart_three, cylToCart_four]
  refine ⟨by linear_combination (u 0) ^ 2 * hcs, ?_, ?_,
    by rw [hcos2, hsin2]; field_simp [hu]; ring, by rw [hcos2, hsin2]; field_simp [hu]; ring,
    by rw [hcos2, hsin2]; field_simp [hu]; ring, by rw [hcos2, hsin2]; field_simp [hu]; ring,
    ?_, by rw [hsin2]; ring, by rw [hcos2]; ring⟩
  · have h : u 0 * Real.cos (u 1) * (u 3 * Real.sin (u 1) + u 4 / u 0 * Real.cos (u 1)) -
        u 0 * Real.sin (u 1) * (u 3 * Real.cos (u 1) - u 4 / u 0 * Real.sin (u 1)) =
        u 4 * (Real.cos (u 1) ^ 2 + Real.sin (u 1) ^ 2) := by field_simp [hu]; ring
    rw [h, hcs, mul_one]
  · have h : u 0 * Real.cos (u 1) * (u 3 * Real.cos (u 1) - u 4 / u 0 * Real.sin (u 1)) +
        u 0 * Real.sin (u 1) * (u 3 * Real.sin (u 1) + u 4 / u 0 * Real.cos (u 1)) =
        u 0 * u 3 * (Real.cos (u 1) ^ 2 + Real.sin (u 1) ^ 2) := by field_simp [hu]; ring
    rw [h, hcs, mul_one]
  · have h : (u 3 * Real.cos (u 1) - u 4 / u 0 * Real.sin (u 1)) ^ 2 + (u 3 * Real.sin (u 1) +
        u 4 / u 0 * Real.cos (u 1)) ^ 2 = ((u 3) ^ 2 + (u 4) ^ 2 / (u 0) ^ 2) *
        (Real.cos (u 1) ^ 2 + Real.sin (u 1) ^ 2) := by field_simp [hu]; ring
    rw [h, hcs, mul_one]

/-- Compatibility of `cartFirstIntegralF1` with `firstIntegralF1` along `cylToCart` on
`{u | u 0 ≠ 0}`. -/
theorem cartFirstIntegralF1_cylToCart (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    cartFirstIntegralF1 k (cylToCart u) = firstIntegralF1 k u := by
  obtain ⟨hxy, hm1, _, hm3, _, hp1, _, _, h2xy, _⟩ := cylToCart_coord_identities hu
  rw [cartFirstIntegralF1_def, firstIntegralF1_def,
    show 2 * k * cylToCart u 0 * cylToCart u 1 = k * (2 * cylToCart u 0 * cylToCart u 1) by ring,
    hxy, hm1, hm3, hp1, cylToCart_two, h2xy]; field_simp [hu]; ring

/-- Compatibility of `cartFirstIntegralF2` with `firstIntegralF2` along `cylToCart` on
`{u | u 0 ≠ 0}`. -/
theorem cartFirstIntegralF2_cylToCart (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    cartFirstIntegralF2 k (cylToCart u) = firstIntegralF2 k u := by
  obtain ⟨hxy, hm1, _, _, hm4, _, hp2, _, _, hdx2⟩ := cylToCart_coord_identities hu
  rw [cartFirstIntegralF2_def, firstIntegralF2_def, show 4 * cylToCart u 2 * cylToCart u 3 *
    cylToCart u 4 = 2 * cylToCart u 2 * (2 * cylToCart u 3 * cylToCart u 4) by ring,
    hxy, hm1, hm4, hp2, hdx2, cylToCart_two]; field_simp [hu]; ring

/-- Compatibility of `cartFirstIntegralF3` with `firstIntegralF3` along `cylToCart` on
`{u | u 0 ≠ 0}`. -/
theorem cartFirstIntegralF3_cylToCart (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    cartFirstIntegralF3 k (cylToCart u) = firstIntegralF3 k u := by
  obtain ⟨hxy, hm1, hm2, _, _, _, _, hp3, _, _⟩ := cylToCart_coord_identities hu
  rw [cartFirstIntegralF3_def, firstIntegralF3_def, hxy, hm1, hm2, hp3, cylToCart_two]
  field_simp [hu]; ring

/-- Global Cartesian algebraic relation `cartFirstIntegralF1^2 + cartFirstIntegralF2^2 =
2 * cartHamiltonian * cartFirstIntegralF3 + k^2` away from the origin `cartPos q = 0`. -/
theorem cartFirstIntegralF1_sq_add_cartFirstIntegralF2_sq (k : ℝ) {q : Fin 5 → ℝ}
    (hq : cartPos q ≠ 0) : cartFirstIntegralF1 k q ^ 2 + cartFirstIntegralF2 k q ^ 2 =
      2 * cartHamiltonian k q * cartFirstIntegralF3 k q + k ^ 2 := by
  rw [cartFirstIntegralF1_def, cartFirstIntegralF2_def, cartHamiltonian_def, keplerPotential_def,
    cartPos_apply, cartFirstIntegralF3_def]
  have hpos := cartDenom_pos hq; set s := √(((q 0) ^ 2 + (q 1) ^ 2) ^ 2 + 16 * (q 2) ^ 2)
  have hsne : s ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hsq : s ^ 2 = ((q 0) ^ 2 + (q 1) ^ 2) ^ 2 + 16 * (q 2) ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hsne]; linear_combination -(k ^ 2) * hsq

private lemma differentiableAt_cart_coords {q : Fin 5 → ℝ} (hq : cartPos q ≠ 0) :
    DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ w 0) q ∧ DifferentiableAt ℝ (fun w ↦ w 1) q ∧
      DifferentiableAt ℝ (fun w ↦ w 2) q ∧ DifferentiableAt ℝ (fun w ↦ w 3) q ∧
      DifferentiableAt ℝ (fun w ↦ w 4) q ∧ DifferentiableAt ℝ cartSqrt q ∧ cartSqrt q ≠ 0 :=
  ⟨differentiableAt_fin5 q 0, differentiableAt_fin5 q 1, differentiableAt_fin5 q 2,
    differentiableAt_fin5 q 3, differentiableAt_fin5 q 4, differentiableAt_cartSqrt hq,
    Real.sqrt_ne_zero'.mpr (cartDenom_pos hq)⟩

/-- `cartFirstIntegralF1 k` is differentiable at every Cartesian state `q` with `cartPos q ≠ 0`. -/
theorem differentiableAt_cartFirstIntegralF1 (k : ℝ) {q : Fin 5 → ℝ} (hq : cartPos q ≠ 0) :
    DifferentiableAt ℝ (cartFirstIntegralF1 k) q := by
  rw [show cartFirstIntegralF1 k = fun w : Fin 5 → ℝ ↦ -2 * w 2 * ((w 3) ^ 2 - (w 4) ^ 2) +
    (w 0 * w 4 - w 1 * w 3) * (w 0 * w 3 - w 1 * w 4) + 2 * k * w 0 * w 1 / cartSqrt w
    from funext (cartFirstIntegralF1_def k)]
  obtain ⟨h0, h1, h2, h3, h4, hs, hsne⟩ := differentiableAt_cart_coords hq
  exact (((h2.const_mul (-2)).fun_mul ((h3.fun_pow 2).fun_sub (h4.fun_pow 2))).fun_add
    (((h0.fun_mul h4).fun_sub (h1.fun_mul h3)).fun_mul
      ((h0.fun_mul h3).fun_sub (h1.fun_mul h4)))).fun_add
    (differentiableAt_fun_div ((h0.const_mul (2 * k)).fun_mul h1) hs hsne)

/-- `cartFirstIntegralF2 k` is differentiable at every Cartesian state `q` with `cartPos q ≠ 0`. -/
theorem differentiableAt_cartFirstIntegralF2 (k : ℝ) {q : Fin 5 → ℝ} (hq : cartPos q ≠ 0) :
    DifferentiableAt ℝ (cartFirstIntegralF2 k) q := by
  rw [show cartFirstIntegralF2 k = fun w : Fin 5 → ℝ ↦ 4 * w 2 * w 3 * w 4 -
    (w 0 * w 4 - w 1 * w 3) * (w 0 * w 4 + w 1 * w 3) +
      k * ((w 0) ^ 2 - (w 1) ^ 2) / cartSqrt w from funext (cartFirstIntegralF2_def k)]
  obtain ⟨h0, h1, h2, h3, h4, hs, hsne⟩ := differentiableAt_cart_coords hq
  exact ((((h2.const_mul 4).fun_mul h3).fun_mul h4).fun_sub (((h0.fun_mul h4).fun_sub
    (h1.fun_mul h3)).fun_mul ((h0.fun_mul h4).fun_add (h1.fun_mul h3)))).fun_add
    (differentiableAt_fun_div (((h0.fun_pow 2).fun_sub (h1.fun_pow 2)).const_mul k) hs hsne)

/-- `cartFirstIntegralF3 k` is differentiable at every Cartesian state `q` with `cartPos q ≠ 0`. -/
theorem differentiableAt_cartFirstIntegralF3 (k : ℝ) {q : Fin 5 → ℝ} (hq : cartPos q ≠ 0) :
    DifferentiableAt ℝ (cartFirstIntegralF3 k) q := by
  rw [show cartFirstIntegralF3 k = fun w : Fin 5 → ℝ ↦ 4 * (w 2) ^ 2 * ((w 3) ^ 2 + (w 4) ^ 2) -
    4 * w 2 * (w 0 * w 3 + w 1 * w 4) * (w 0 * w 4 - w 1 * w 3) +
    ((w 0) ^ 2 + (w 1) ^ 2) * (w 0 * w 4 - w 1 * w 3) ^ 2 + 8 * k * (w 2) ^ 2 / cartSqrt w
    from funext (cartFirstIntegralF3_def k)]
  obtain ⟨h0, h1, h2, h3, h4, hs, hsne⟩ := differentiableAt_cart_coords hq
  exact (((((h2.fun_pow 2).const_mul 4).fun_mul ((h3.fun_pow 2).fun_add (h4.fun_pow 2))).fun_sub
    (((h2.const_mul 4).fun_mul ((h0.fun_mul h3).fun_add (h1.fun_mul h4))).fun_mul
      ((h0.fun_mul h4).fun_sub (h1.fun_mul h3)))).fun_add (((h0.fun_pow 2).fun_add
        (h1.fun_pow 2)).fun_mul (((h0.fun_mul h4).fun_sub (h1.fun_mul h3)).fun_pow 2))).fun_add
    (differentiableAt_fun_div ((h2.fun_pow 2).const_mul (8 * k)) hs hsne)

private lemma hasDerivAt_cart_line {q : Fin 5 → ℝ} (v : Fin 5 → ℝ) (hq : cartPos q ≠ 0) :
    (∀ i : Fin 5, HasDerivAt (fun t : ℝ ↦ (q + t • v) i) (v i) 0) ∧
      HasDerivAt (fun t : ℝ ↦ cartSqrt (q + t • v)) ((2 * ((q 0) ^ 2 + (q 1) ^ 2) *
        (q 0 * v 0 + q 1 * v 1) + 16 * q 2 * v 2) / cartSqrt q) 0 ∧ cartSqrt q ≠ 0 :=
  ⟨fun i ↦ hasDerivAt_coord_add_smul q v i, hasDerivAt_cartSqrt_line v hq,
    Real.sqrt_ne_zero'.mpr (cartDenom_pos hq)⟩
private lemma cart_field_alg_zero (k : ℝ) {q : Fin 5 → ℝ} (hq : cartPos q ≠ 0) {d : ℝ}
    (hd : cartKeplerField k q 0 = q 3 → cartKeplerField k q 1 = q 4 →
      cartKeplerField k q 2 = (q 0 * q 4 - q 1 * q 3) / 2 → cartKeplerField k q 3 =
        (8 * k * q 1 * q 2 - 2 * k * q 0 * ((q 0) ^ 2 + (q 1) ^ 2)) / (cartDenom q * cartSqrt q) →
      cartKeplerField k q 4 = -(2 * k * q 1 * ((q 0) ^ 2 + (q 1) ^ 2) + 8 * k * q 0 * q 2) /
        (cartDenom q * cartSqrt q) →
      cartSqrt q ^ 2 = cartDenom q → cartDenom q ≠ 0 → cartSqrt q ≠ 0 → d = 0) : d = 0 :=
  hd (cartKeplerField_zero k q) (cartKeplerField_one k q) (cartKeplerField_two k q)
    (cartKeplerField_three_eq k q) (cartKeplerField_four_eq k q) (cartSqrt_sq hq)
    (cartDenom_pos hq).ne' (Real.sqrt_ne_zero'.mpr (cartDenom_pos hq))

/-- `cartFirstIntegralF1 k` is conserved infinitesimally along `cartKeplerField k` at every state
`q` with `cartPos q ≠ 0` (including along the vertical axis `x = y = 0, z ≠ 0`). -/
theorem fderiv_cartFirstIntegralF1_cartKeplerField (k : ℝ) {q : Fin 5 → ℝ} (hq : cartPos q ≠ 0) :
    fderiv ℝ (cartFirstIntegralF1 k) q (cartKeplerField k q) = 0 := by
  refine fderiv_apply_eq_of_hasDerivAt (differentiableAt_cartFirstIntegralF1 k hq) ?_
  set v := cartKeplerField k q
  rw [show (fun t : ℝ ↦ cartFirstIntegralF1 k (q + t • v)) = fun t : ℝ ↦ -2 * (q + t • v) 2 *
    (((q + t • v) 3) ^ 2 - ((q + t • v) 4) ^ 2) + ((q + t • v) 0 * (q + t • v) 4 -
      (q + t • v) 1 * (q + t • v) 3) * ((q + t • v) 0 * (q + t • v) 3 -
      (q + t • v) 1 * (q + t • v) 4) + 2 * k * (q + t • v) 0 * (q + t • v) 1 /
      cartSqrt (q + t • v) from funext fun t ↦ cartFirstIntegralF1_def k _]
  obtain ⟨hc, hs, hsne⟩ := hasDerivAt_cart_line v hq
  refine (((((hc 2).const_mul (-2)).fun_mul (((hc 3).fun_pow 2).fun_sub
    ((hc 4).fun_pow 2))).fun_add ((((hc 0).fun_mul (hc 4)).fun_sub
      ((hc 1).fun_mul (hc 3))).fun_mul (((hc 0).fun_mul (hc 3)).fun_sub
        ((hc 1).fun_mul (hc 4))))).fun_add ((((hc 0).const_mul (2 * k)).fun_mul (hc 1)).fun_div hs
          (by simpa using hsne))).congr_deriv ?_
  refine cart_field_alg_zero k hq fun hv0 hv1 hv2 hv3 hv4 hsq hdne hsne' ↦ ?_
  simp only [zero_smul, add_zero, v, hv0, hv1, hv2, hv3, hv4, Nat.reduceSub, pow_one,
    Nat.cast_ofNat]
  field_simp [hdne, hsne']; rw [hsq]; dsimp only [cartDenom]; ring

/-- `cartFirstIntegralF2 k` is conserved infinitesimally along `cartKeplerField k` at every state
`q` with `cartPos q ≠ 0` (including along the vertical axis `x = y = 0, z ≠ 0`). -/
theorem fderiv_cartFirstIntegralF2_cartKeplerField (k : ℝ) {q : Fin 5 → ℝ} (hq : cartPos q ≠ 0) :
    fderiv ℝ (cartFirstIntegralF2 k) q (cartKeplerField k q) = 0 := by
  refine fderiv_apply_eq_of_hasDerivAt (differentiableAt_cartFirstIntegralF2 k hq) ?_
  set v := cartKeplerField k q
  rw [show (fun t : ℝ ↦ cartFirstIntegralF2 k (q + t • v)) = fun t : ℝ ↦ 4 * (q + t • v) 2 *
    (q + t • v) 3 * (q + t • v) 4 - ((q + t • v) 0 * (q + t • v) 4 - (q + t • v) 1 *
      (q + t • v) 3) * ((q + t • v) 0 * (q + t • v) 4 + (q + t • v) 1 * (q + t • v) 3) +
      k * (((q + t • v) 0) ^ 2 - ((q + t • v) 1) ^ 2) / cartSqrt (q + t • v)
    from funext fun t ↦ cartFirstIntegralF2_def k _]
  obtain ⟨hc, hs, hsne⟩ := hasDerivAt_cart_line v hq
  refine ((((((hc 2).const_mul 4).fun_mul (hc 3)).fun_mul (hc 4)).fun_sub
    ((((hc 0).fun_mul (hc 4)).fun_sub ((hc 1).fun_mul (hc 3))).fun_mul
      (((hc 0).fun_mul (hc 4)).fun_add ((hc 1).fun_mul (hc 3))))).fun_add
    (((((hc 0).fun_pow 2).fun_sub ((hc 1).fun_pow 2)).const_mul k).fun_div hs
      (by simpa using hsne))).congr_deriv ?_
  refine cart_field_alg_zero k hq fun hv0 hv1 hv2 hv3 hv4 hsq hdne hsne' ↦ ?_
  simp only [zero_smul, add_zero, v, hv0, hv1, hv2, hv3, hv4, Nat.reduceSub, pow_one,
    Nat.cast_ofNat]
  field_simp [hdne, hsne']; rw [hsq]; dsimp only [cartDenom]; ring

/-- `cartFirstIntegralF3 k` is conserved infinitesimally along `cartKeplerField k` at every state
`q` with `cartPos q ≠ 0` (including along the vertical axis `x = y = 0, z ≠ 0`). -/
theorem fderiv_cartFirstIntegralF3_cartKeplerField (k : ℝ) {q : Fin 5 → ℝ} (hq : cartPos q ≠ 0) :
    fderiv ℝ (cartFirstIntegralF3 k) q (cartKeplerField k q) = 0 := by
  refine fderiv_apply_eq_of_hasDerivAt (differentiableAt_cartFirstIntegralF3 k hq) ?_
  set v := cartKeplerField k q
  rw [show (fun t : ℝ ↦ cartFirstIntegralF3 k (q + t • v)) = fun t : ℝ ↦ 4 * ((q + t • v) 2) ^ 2 *
    (((q + t • v) 3) ^ 2 + ((q + t • v) 4) ^ 2) - 4 * (q + t • v) 2 * ((q + t • v) 0 *
      (q + t • v) 3 + (q + t • v) 1 * (q + t • v) 4) * ((q + t • v) 0 * (q + t • v) 4 -
      (q + t • v) 1 * (q + t • v) 3) + (((q + t • v) 0) ^ 2 + ((q + t • v) 1) ^ 2) *
      ((q + t • v) 0 * (q + t • v) 4 - (q + t • v) 1 * (q + t • v) 3) ^ 2 + 8 * k *
      ((q + t • v) 2) ^ 2 / cartSqrt (q + t • v) from funext fun t ↦ cartFirstIntegralF3_def k _]
  obtain ⟨hc, hs, hsne⟩ := hasDerivAt_cart_line v hq
  refine (((((((hc 2).fun_pow 2).const_mul 4).fun_mul (((hc 3).fun_pow 2).fun_add
    ((hc 4).fun_pow 2))).fun_sub ((((hc 2).const_mul 4).fun_mul (((hc 0).fun_mul (hc 3)).fun_add
      ((hc 1).fun_mul (hc 4)))).fun_mul (((hc 0).fun_mul (hc 4)).fun_sub
        ((hc 1).fun_mul (hc 3))))).fun_add ((((hc 0).fun_pow 2).fun_add
          ((hc 1).fun_pow 2)).fun_mul ((((hc 0).fun_mul (hc 4)).fun_sub
            ((hc 1).fun_mul (hc 3))).fun_pow 2))).fun_add ((((hc 2).fun_pow 2).const_mul
              (8 * k)).fun_div hs (by simpa using hsne))).congr_deriv ?_
  refine cart_field_alg_zero k hq fun hv0 hv1 hv2 hv3 hv4 hsq hdne hsne' ↦ ?_
  simp only [zero_smul, add_zero, v, hv0, hv1, hv2, hv3, hv4, Nat.reduceSub, pow_one,
    Nat.cast_ofNat]
  field_simp [hdne, hsne']; rw [hsq]; dsimp only [cartDenom]; ring

private lemma cart_const_on_trajectory {F : (Fin 5 → ℝ) → ℝ} (k : ℝ)
    (hFd : ∀ {q : Fin 5 → ℝ}, cartPos q ≠ 0 → DifferentiableAt ℝ F q)
    (hF0 : ∀ {q : Fin 5 → ℝ}, cartPos q ≠ 0 → fderiv ℝ F q (cartKeplerField k q) = 0)
    {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cartKeplerField k (γ t)) s t)
    (hpos : ∀ t ∈ s, cartPos (γ t) ≠ 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    F (γ t) = F (γ t₀) := by
  refine is_const_on_isPreconnected_of_hasDerivWithinAt_zero (f := fun τ ↦ F (γ τ)) hs
    (fun τ hτ ↦ ?_) ht₀ ht
  have hcomp := (hFd (hpos τ hτ)).hasFDerivAt.comp_hasDerivWithinAt τ (hγ τ hτ)
  rwa [hF0 (hpos τ hτ)] at hcomp

/-- Conservation of `cartFirstIntegralF1 k` along any Cartesian Kepler trajectory on a
preconnected set `s` avoiding the origin `cartPos = 0`. -/
theorem cartFirstIntegralF1_const_on_trajectory (k : ℝ) {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cartKeplerField k (γ t)) s t)
    (hpos : ∀ t ∈ s, cartPos (γ t) ≠ 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    cartFirstIntegralF1 k (γ t) = cartFirstIntegralF1 k (γ t₀) := cart_const_on_trajectory k
  (differentiableAt_cartFirstIntegralF1 k) (fderiv_cartFirstIntegralF1_cartKeplerField k)
  hs hγ hpos ht₀ ht

/-- Conservation of `cartFirstIntegralF2 k` along any Cartesian Kepler trajectory on a
preconnected set `s` avoiding the origin `cartPos = 0`. -/
theorem cartFirstIntegralF2_const_on_trajectory (k : ℝ) {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cartKeplerField k (γ t)) s t)
    (hpos : ∀ t ∈ s, cartPos (γ t) ≠ 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    cartFirstIntegralF2 k (γ t) = cartFirstIntegralF2 k (γ t₀) := cart_const_on_trajectory k
  (differentiableAt_cartFirstIntegralF2 k) (fderiv_cartFirstIntegralF2_cartKeplerField k)
  hs hγ hpos ht₀ ht

/-- Conservation of `cartFirstIntegralF3 k` along any Cartesian Kepler trajectory on a
preconnected set `s` avoiding the origin `cartPos = 0`. -/
theorem cartFirstIntegralF3_const_on_trajectory (k : ℝ) {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cartKeplerField k (γ t)) s t)
    (hpos : ∀ t ∈ s, cartPos (γ t) ≠ 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    cartFirstIntegralF3 k (γ t) = cartFirstIntegralF3 k (γ t₀) := cart_const_on_trajectory k
  (differentiableAt_cartFirstIntegralF3 k) (fderiv_cartFirstIntegralF3_cartKeplerField k)
  hs hγ hpos ht₀ ht

end QuadraticFirstIntegrals

end HeisenbergKepler

end Papers.arxiv_2311_15746
