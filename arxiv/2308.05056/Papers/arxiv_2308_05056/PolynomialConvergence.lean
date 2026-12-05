module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mikhail Karapetyants and Szilárd Csaba László, "A Nesterov type algorithm with double Tikhonov
regularization: fast convergence of the function values and strong convergence to the minimal norm
solution", arXiv:2308.05056 (v1, 2023-08-09), https://arxiv.org/abs/2308.05056. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2308_05056.PolynomialParameters
public import Papers.arxiv_2308_05056.StrongConvergence

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-!
# Polynomial-Parameter Double Tikhonov Algorithm and Strong Convergence Rates

Explicit polynomial-parameter double Tikhonov algorithm `(tdiscgenp)` (using the repaired `(Cp)`
coefficient `polyTikhonovParamCp`), exact trajectory equivalence with the general algorithm
`(tdiscgen)`, polynomial strong convergence and $\mathcal{O}(k^{-p})$ / $o(k^{-p/2})$ asymptotic
rates, and concrete end-to-end convergence witnesses on `EuclideanSpace ℝ (Fin 2)`
(`mksl-final.tex`, `arXiv:2308.05056v1`).

## Main declarations

- **Polynomial-parameter algorithm `(tdiscgenp)` (`Papers.arxiv_2308_05056`)**:
  `polyDoubleTikhonovX`, `polyDoubleTikhonovX_def`, `polyDoubleTikhonovX_zero`,
  `polyDoubleTikhonovX_one`, `polyDoubleTikhonovY`, `polyDoubleTikhonovY_def`,
  `polyDoubleTikhonovY_zero`, `polyDoubleTikhonovY_one`,
  `polyDoubleTikhonovX_eq_doubleTikhonovX`, `polyDoubleTikhonovY_eq_doubleTikhonovY`,
  `polyDoubleTikhonovY_eq_of_ge_one`, `polyDoubleTikhonovY_eq_self_of_singular`,
  `polyDoubleTikhonovY_eq_of_regular`, `polyDoubleTikhonovX_succ`.
- **Polynomial asymptotic rate equivalences (`Papers.arxiv_2308_05056`)**:
  `isLittleO_polyEps_iff_rpow_neg`, `isBigO_polyEps_iff_rpow_neg`,
  `isLittleO_sqrt_polyEps_iff_rpow_neg_div_two`.
- **Strong convergence and polynomial rates (`Papers.arxiv_2308_05056`)**:
  `strongConvergence_intro_poly`, `strongConvergence_poly`, `strongConvergence_poly_Ioo`,
  `tendsto_polyDoubleTikhonovX_minNormMinimizer`, `tendsto_polyDoubleTikhonovY_minNormMinimizer`,
  `isLittleO_tikhonovQuadObj_polyDoubleTikhonovX`, `isBigO_sub_min_polyDoubleTikhonovX`,
  `isBigO_sub_min_polyDoubleTikhonovY`, `isLittleO_polyDoubleTikhonovX_sub_prev`,
  `isLittleO_polyDoubleTikhonovX_sub_Y`, `isLittleO_grad_polyDoubleTikhonovX`,
  `isLittleO_grad_polyDoubleTikhonovY`.
- **Concrete planar quadratic convergence theorems (`Papers.arxiv_2308_05056`)**:
  `tendsto_polyDoubleTikhonov_planarQuad`, `tendsto_polyDoubleTikhonov_shiftedPlanarQuad`.

## Source correspondence

From `mksl-final.tex` (`arXiv:2308.05056v1`):
- Section 1 (`lines 178–183`, summary theorem for Algorithm `\eqref{tdiscgen}` with
  $\varepsilon_k = c / k^p$ and $q_k = a k^q$): `strongConvergence_intro_poly`.
- Section 4 (`lines 570–578`, Algorithm `\eqref{tdiscgenp}` with repaired `(Cp)`):
  `polyDoubleTikhonovX`, `polyDoubleTikhonovY`, `polyDoubleTikhonovX_eq_doubleTikhonovX`,
  `polyDoubleTikhonovY_eq_doubleTikhonovY`, `polyDoubleTikhonovY_eq_self_of_singular`,
  `polyDoubleTikhonovY_eq_of_regular`, `polyDoubleTikhonovX_succ`.
- Section 4 (`lines 581–607`):
  `strongConvergence_poly`, `strongConvergence_poly_Ioo`, and component theorems
  `tendsto_polyDoubleTikhonovX_minNormMinimizer`, `tendsto_polyDoubleTikhonovY_minNormMinimizer`,
  `isLittleO_tikhonovQuadObj_polyDoubleTikhonovX`, `isBigO_sub_min_polyDoubleTikhonovX`,
  `isBigO_sub_min_polyDoubleTikhonovY`, `isLittleO_polyDoubleTikhonovX_sub_prev`,
  `isLittleO_polyDoubleTikhonovX_sub_Y`, `isLittleO_grad_polyDoubleTikhonovX`,
  `isLittleO_grad_polyDoubleTikhonovY`.
- Section 5 (`lines 616–648`, planar quadratic family $f(x, y) = (\alpha x + \beta y)^2$ and
  shifted affine-line minimizer variant):
  `tendsto_polyDoubleTikhonov_planarQuad`, `tendsto_polyDoubleTikhonov_shiftedPlanarQuad`.

## Formalization Notes

In `mksl-final.tex` (Section 4, `(Cp)` on line 566 and
`\eqref{tdiscgenp}` on line 574), expanding condition `(C)` (line 174) for $q_k = a k^q$ and
$\varepsilon_k = c / k^p$ yields $-c s (k - 1)^p$ as the second term inside the numerator
parenthesis rather than $-c (k - 1)^p$. Accordingly, `polyDoubleTikhonovX` and
`polyDoubleTikhonovY` use the repaired coefficient `polyTikhonovParamCp`, which agrees identically
with `tikhonovParamC s (polyEps c p) (polyQ a q)` (`tikhonovParamC_poly_eq_repaired_Cp`). See
`README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2308_05056

/-! ### 1. Explicit Polynomial-Parameter Algorithm `(tdiscgenp)` -/

section PolynomialAlgorithm

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Primary iterate sequence `(x_k)` of the polynomial-parameter double Tikhonov algorithm
`(tdiscgenp)` driven by `polyInertialParamBp`, the repaired Tikhonov parameter
`polyTikhonovParamCp`, and `polyEps`. -/
noncomputable def polyDoubleTikhonovX (g : H → H) (s a q c p : ℝ) (x₀ x₁ : H) : ℕ → H :=
  doubleTikhonovX g s (polyInertialParamBp s a q c p) (polyTikhonovParamCp s a q c p)
    (polyEps c p) x₀ x₁

theorem polyDoubleTikhonovX_def (g : H → H) (s a q c p : ℝ) (x₀ x₁ : H) :
    polyDoubleTikhonovX g s a q c p x₀ x₁ =
      doubleTikhonovX g s (polyInertialParamBp s a q c p) (polyTikhonovParamCp s a q c p)
        (polyEps c p) x₀ x₁ := rfl

/-- Extrapolated iterate sequence `(y_k)` of the polynomial-parameter double Tikhonov algorithm
`(tdiscgenp)` driven by `polyInertialParamBp`, the repaired Tikhonov parameter
`polyTikhonovParamCp`, and `polyEps`. -/
noncomputable def polyDoubleTikhonovY (g : H → H) (s a q c p : ℝ) (x₀ x₁ : H) : ℕ → H :=
  doubleTikhonovY g s (polyInertialParamBp s a q c p) (polyTikhonovParamCp s a q c p)
    (polyEps c p) x₀ x₁

theorem polyDoubleTikhonovY_def (g : H → H) (s a q c p : ℝ) (x₀ x₁ : H) :
    polyDoubleTikhonovY g s a q c p x₀ x₁ =
      doubleTikhonovY g s (polyInertialParamBp s a q c p) (polyTikhonovParamCp s a q c p)
        (polyEps c p) x₀ x₁ := rfl

@[simp]
theorem polyDoubleTikhonovX_zero (g : H → H) (s a q c p : ℝ) (x₀ x₁ : H) :
    polyDoubleTikhonovX g s a q c p x₀ x₁ 0 = x₀ := by
  rw [polyDoubleTikhonovX_def, doubleTikhonovX_zero]

@[simp]
theorem polyDoubleTikhonovX_one (g : H → H) (s a q c p : ℝ) (x₀ x₁ : H) :
    polyDoubleTikhonovX g s a q c p x₀ x₁ 1 = x₁ := by
  rw [polyDoubleTikhonovX_def, doubleTikhonovX_one]

@[simp]
theorem polyDoubleTikhonovY_zero (g : H → H) (s a q c p : ℝ) (x₀ x₁ : H) :
    polyDoubleTikhonovY g s a q c p x₀ x₁ 0 = x₀ := by
  rw [polyDoubleTikhonovY_def, doubleTikhonovY_zero]

@[simp]
theorem polyDoubleTikhonovY_one (g : H → H) (s a q c p : ℝ) (x₀ x₁ : H) :
    polyDoubleTikhonovY g s a q c p x₀ x₁ 1 = x₁ := by
  rw [polyDoubleTikhonovY_def, doubleTikhonovY_succ]
  simp

/-- Pointwise equality between `polyDoubleTikhonovX` and the general recurrence `doubleTikhonovX`
instantiated at `ε = polyEps c p` and `q = polyQ a q` whenever `0 < s`, `0 < a`, `0 < c`, and
`0 < p`. -/
theorem polyDoubleTikhonovX_eq_doubleTikhonovX (g : H → H) {s a q c p : ℝ} (x₀ x₁ : H)
    (hs : 0 < s) (ha : 0 < a) (hc : 0 < c) (hp : 0 < p) (k : ℕ) :
    polyDoubleTikhonovX g s a q c p x₀ x₁ k =
      doubleTikhonovX g s (inertialParam s (polyEps c p) (polyQ a q))
        (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁ k := by
  have hb : polyInertialParamBp s a q c p = inertialParam s (polyEps c p) (polyQ a q) :=
    funext fun n ↦ (inertialParam_poly_eq_Bp hs ha hc hp n).symm
  have hc' : polyTikhonovParamCp s a q c p = tikhonovParamC s (polyEps c p) (polyQ a q) :=
    funext fun m ↦ (tikhonovParamC_poly_eq_repaired_Cp hs ha hc hp m).symm
  rw [polyDoubleTikhonovX_def, hb, hc']

/-- Pointwise equality between `polyDoubleTikhonovY` and the general recurrence `doubleTikhonovY`
instantiated at `ε = polyEps c p` and `q = polyQ a q` whenever `0 < s`, `0 < a`, `0 < c`, and
`0 < p`. -/
theorem polyDoubleTikhonovY_eq_doubleTikhonovY (g : H → H) {s a q c p : ℝ} (x₀ x₁ : H)
    (hs : 0 < s) (ha : 0 < a) (hc : 0 < c) (hp : 0 < p) (k : ℕ) :
    polyDoubleTikhonovY g s a q c p x₀ x₁ k =
      doubleTikhonovY g s (inertialParam s (polyEps c p) (polyQ a q))
        (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁ k := by
  have hb : polyInertialParamBp s a q c p = inertialParam s (polyEps c p) (polyQ a q) :=
    funext fun n ↦ (inertialParam_poly_eq_Bp hs ha hc hp n).symm
  have hc' : polyTikhonovParamCp s a q c p = tikhonovParamC s (polyEps c p) (polyQ a q) :=
    funext fun m ↦ (tikhonovParamC_poly_eq_repaired_Cp hs ha hc hp m).symm
  rw [polyDoubleTikhonovY_def, hb, hc']

/-- Extrapolation step of `polyDoubleTikhonovY` for all `1 ≤ k` in terms of `polyInertialParamBp`
and `polyTikhonovParamCp`. -/
theorem polyDoubleTikhonovY_eq_of_ge_one (g : H → H) (s a q c p : ℝ) (x₀ x₁ : H) {k : ℕ}
    (hk : 1 ≤ k) :
    polyDoubleTikhonovY g s a q c p x₀ x₁ k =
      polyDoubleTikhonovX g s a q c p x₀ x₁ k +
        polyInertialParamBp s a q c p (k - 1) •
          (polyDoubleTikhonovX g s a q c p x₀ x₁ k -
            polyDoubleTikhonovX g s a q c p x₀ x₁ (k - 1)) -
        polyTikhonovParamCp s a q c p k • polyDoubleTikhonovX g s a q c p x₀ x₁ k := by
  rw [polyDoubleTikhonovY_def, polyDoubleTikhonovX_def]
  exact doubleTikhonovY_eq_of_ge_one g s (polyInertialParamBp s a q c p)
    (polyTikhonovParamCp s a q c p) (polyEps c p) x₀ x₁ hk

/-- Singular branch of `(tdiscgenp)`: whenever `1 ≤ k` and
`k = 1 ∨ (k : ℝ) = (c * s) ^ (1 / p) ∨ (k : ℝ) = (c * s) ^ (1 / p) + 1`, the extrapolated point
satisfies `y_k = x_k`. -/
theorem polyDoubleTikhonovY_eq_self_of_singular (g : H → H) (s a q c p : ℝ) (x₀ x₁ : H) {k : ℕ}
    (hk : 1 ≤ k)
    (hsing : k = 1 ∨ (k : ℝ) = (c * s) ^ (1 / p) ∨ (k : ℝ) = (c * s) ^ (1 / p) + 1) :
    polyDoubleTikhonovY g s a q c p x₀ x₁ k = polyDoubleTikhonovX g s a q c p x₀ x₁ k := by
  rw [polyDoubleTikhonovY_eq_of_ge_one g s a q c p x₀ x₁ hk]
  have hkm1 : k - 1 + 1 = k := by omega
  have hb0 : polyInertialParamBp s a q c p (k - 1) = 0 := by
    rw [polyInertialParamBp_def]
    dsimp only
    rw [hkm1]
    simp only [hsing, ↓reduceIte]
  have hc_cond : k ≤ 1 ∨ (k : ℝ) = (c * s) ^ (1 / p) ∨ (k : ℝ) = (c * s) ^ (1 / p) + 1 := by
    rcases hsing with rfl | h1 | h2
    · exact Or.inl le_rfl
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  have hc0 : polyTikhonovParamCp s a q c p k = 0 := by
    rw [polyTikhonovParamCp_def]
    simp only [hc_cond, ↓reduceIte]
  rw [hb0, hc0, zero_smul, zero_smul, add_zero, sub_zero]

/-- Regular branch of `(tdiscgenp)` (with repaired `(Cp)`): whenever `2 ≤ k`,
`(k : ℝ) ≠ (c * s) ^ (1 / p)`, and `(k : ℝ) ≠ (c * s) ^ (1 / p) + 1`, `polyDoubleTikhonovY`
satisfies the explicit rational-power extrapolation formula. -/
theorem polyDoubleTikhonovY_eq_of_regular (g : H → H) (s a q c p : ℝ) (x₀ x₁ : H) {k : ℕ}
    (hk : 2 ≤ k) (h1 : (k : ℝ) ≠ (c * s) ^ (1 / p)) (h2 : (k : ℝ) ≠ (c * s) ^ (1 / p) + 1) :
    polyDoubleTikhonovY g s a q c p x₀ x₁ k =
      polyDoubleTikhonovX g s a q c p x₀ x₁ k +
        (((k : ℝ) ^ p * (a * ((k : ℝ) - 1) ^ q - s) *
            (a * (((k : ℝ) - 1) ^ p - c * s) ^ 2 * ((k : ℝ) - 1) ^ q -
              2 * s * ((k : ℝ) - 1) ^ (2 * p))) /
          (a ^ 2 * ((k : ℝ) - 1) ^ (q + p) * (k : ℝ) ^ q *
            (((k : ℝ) - 1) ^ p - c * s) * ((k : ℝ) ^ p - c * s))) •
          (polyDoubleTikhonovX g s a q c p x₀ x₁ k -
            polyDoubleTikhonovX g s a q c p x₀ x₁ (k - 1)) -
        ((2 * s ^ 2 * (k : ℝ) ^ p *
            (((k : ℝ) - 1) ^ p * (k : ℝ) ^ p - c * s * ((k : ℝ) - 1) ^ p -
              a * c * ((k : ℝ) - 1) ^ q * (k : ℝ) ^ p +
              a * c * ((k : ℝ) - 1) ^ (q + p))) /
          (a ^ 2 * ((k : ℝ) - 1) ^ q * (k : ℝ) ^ q *
            (((k : ℝ) - 1) ^ p - c * s) * ((k : ℝ) ^ p - c * s) ^ 2)) •
          polyDoubleTikhonovX g s a q c p x₀ x₁ k := by
  rw [polyDoubleTikhonovY_eq_of_ge_one g s a q c p x₀ x₁ (by omega)]
  have hkm1 : k - 1 + 1 = k := by omega
  have hb_not : ¬ (k = 1 ∨ (k : ℝ) = (c * s) ^ (1 / p) ∨ (k : ℝ) = (c * s) ^ (1 / p) + 1) := by
    rintro (rfl | h | h) <;> [omega; exact h1 h; exact h2 h]
  have hc_not : ¬ (k ≤ 1 ∨ (k : ℝ) = (c * s) ^ (1 / p) ∨ (k : ℝ) = (c * s) ^ (1 / p) + 1) := by
    rintro (h | h | h) <;> [omega; exact h1 h; exact h2 h]
  have hb_reg :
      polyInertialParamBp s a q c p (k - 1) =
        ((k : ℝ) ^ p * (a * ((k : ℝ) - 1) ^ q - s) *
            (a * (((k : ℝ) - 1) ^ p - c * s) ^ 2 * ((k : ℝ) - 1) ^ q -
              2 * s * ((k : ℝ) - 1) ^ (2 * p))) /
          (a ^ 2 * ((k : ℝ) - 1) ^ (q + p) * (k : ℝ) ^ q *
            (((k : ℝ) - 1) ^ p - c * s) * ((k : ℝ) ^ p - c * s)) := by
    rw [polyInertialParamBp_def]
    dsimp only
    rw [hkm1]
    simp only [hb_not, ↓reduceIte]
  have hc_reg :
      polyTikhonovParamCp s a q c p k =
        (2 * s ^ 2 * (k : ℝ) ^ p *
            (((k : ℝ) - 1) ^ p * (k : ℝ) ^ p - c * s * ((k : ℝ) - 1) ^ p -
              a * c * ((k : ℝ) - 1) ^ q * (k : ℝ) ^ p +
              a * c * ((k : ℝ) - 1) ^ (q + p))) /
          (a ^ 2 * ((k : ℝ) - 1) ^ q * (k : ℝ) ^ q *
            (((k : ℝ) - 1) ^ p - c * s) * ((k : ℝ) ^ p - c * s) ^ 2) := by
    rw [polyTikhonovParamCp_def]
    simp only [hc_not, ↓reduceIte]
  rw [hb_reg, hc_reg]

/-- Gradient-regularization update step of `(tdiscgenp)` for all `1 ≤ k`:
$x_{k+1} = y_k - s g(y_k) - (c s / k^p) y_k$. -/
theorem polyDoubleTikhonovX_succ (g : H → H) (s a q c p : ℝ) (x₀ x₁ : H) {k : ℕ} (hk : 1 ≤ k) :
    polyDoubleTikhonovX g s a q c p x₀ x₁ (k + 1) =
      polyDoubleTikhonovY g s a q c p x₀ x₁ k -
        s • g (polyDoubleTikhonovY g s a q c p x₀ x₁ k) -
        (c * s / (k : ℝ) ^ p) • polyDoubleTikhonovY g s a q c p x₀ x₁ k := by
  rw [polyDoubleTikhonovX_def, polyDoubleTikhonovY_def,
    doubleTikhonovX_succ_eq_of_ge_one _ _ _ _ _ _ _ hk, polyEps_def,
    show s * (c / (k : ℝ) ^ p) = c * s / (k : ℝ) ^ p by ring]

end PolynomialAlgorithm

/-! ### 2. Polynomial Asymptotic Rate Equivalences -/

section RateEquivalences

private lemma polyEps_eventuallyEq_mul_rpow_neg (c p : ℝ) :
    polyEps c p =ᶠ[atTop] fun k : ℕ ↦ c * (k : ℝ) ^ (-p) := by
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [polyEps_def, Real.rpow_neg hk_pos.le, div_eq_mul_inv]

private lemma sqrt_polyEps_eventuallyEq_mul_rpow_neg_div_two {c : ℝ} (hc : 0 ≤ c) (p : ℝ) :
    (fun k : ℕ ↦ Real.sqrt (polyEps c p k)) =ᶠ[atTop]
      fun k : ℕ ↦ Real.sqrt c * (k : ℝ) ^ (-p / 2) := by
  filter_upwards [polyEps_eventuallyEq_mul_rpow_neg c p] with k hk
  rw [hk, Real.sqrt_mul hc, Real.sqrt_eq_rpow ((k : ℝ) ^ (-p)),
    ← Real.rpow_mul (Nat.cast_nonneg k), show -p * (1 / 2) = -p / 2 by ring]

/-- For `0 < c`, `u =o[atTop] polyEps c p` is equivalent to
`u =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-p))`. -/
theorem isLittleO_polyEps_iff_rpow_neg {E : Type*} [SeminormedAddCommGroup E] {u : ℕ → E}
    {c p : ℝ} (hc : 0 < c) :
    u =o[atTop] polyEps c p ↔ u =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-p) := by
  have hev := polyEps_eventuallyEq_mul_rpow_neg c p
  constructor
  · intro h
    exact ((h.congr' EventuallyEq.rfl hev).const_mul_right (inv_ne_zero hc.ne')).congr'
      EventuallyEq.rfl (Eventually.of_forall fun k ↦ inv_mul_cancel_left₀ hc.ne' ((k : ℝ) ^ (-p)))
  · intro h
    exact (h.const_mul_right hc.ne').congr' EventuallyEq.rfl hev.symm

/-- For `0 < c`, `u =O[atTop] polyEps c p` is equivalent to
`u =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-p))`. -/
theorem isBigO_polyEps_iff_rpow_neg {E : Type*} [SeminormedAddCommGroup E] {u : ℕ → E}
    {c p : ℝ} (hc : 0 < c) :
    u =O[atTop] polyEps c p ↔ u =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-p) := by
  have hev := polyEps_eventuallyEq_mul_rpow_neg c p
  constructor
  · intro h
    exact ((h.congr' EventuallyEq.rfl hev).const_mul_right (inv_ne_zero hc.ne')).congr'
      EventuallyEq.rfl (Eventually.of_forall fun k ↦ inv_mul_cancel_left₀ hc.ne' ((k : ℝ) ^ (-p)))
  · intro h
    exact (h.const_mul_right hc.ne').congr' EventuallyEq.rfl hev.symm

/-- For `0 < c`, `u =o[atTop] (fun k ↦ Real.sqrt (polyEps c p k))` is equivalent to
`u =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-p / 2))`. -/
theorem isLittleO_sqrt_polyEps_iff_rpow_neg_div_two {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → E} {c p : ℝ} (hc : 0 < c) :
    (u =o[atTop] fun k : ℕ ↦ Real.sqrt (polyEps c p k)) ↔
      u =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-p / 2) := by
  have hev := sqrt_polyEps_eventuallyEq_mul_rpow_neg_div_two hc.le p
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  constructor
  · intro h
    exact ((h.congr' EventuallyEq.rfl hev).const_mul_right (inv_ne_zero hsc)).congr'
      EventuallyEq.rfl (Eventually.of_forall fun k ↦ inv_mul_cancel_left₀ hsc ((k : ℝ) ^ (-p / 2)))
  · intro h
    exact (h.const_mul_right hsc).congr' EventuallyEq.rfl hev.symm

end RateEquivalences

/-! ### 3. Strong Convergence and Polynomial Convergence Rates -/

section PolynomialStrongConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma strongConvergence_general_poly {f : H → ℝ} {g : H → H} {L s a q c p : ℝ}
    (x₀ x₁ : H) (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f g)
    (hf_argmin : (Optimization.argminSet f).Nonempty) (hs_pos : 0 < s) (hLs : L * s < 1)
    (ha : 0 < a) (hq_pos : 0 < q) (hq_lt : q < 1) (hc : 0 < c) (hp_pos : 0 < p)
    (hp_lt : p < 2 * q) :
    Tendsto
        (doubleTikhonovX g s (inertialParam s (polyEps c p) (polyQ a q))
          (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁)
        atTop (𝓝 (Optimization.minNormMinimizer f)) ∧
      Tendsto
        (doubleTikhonovY g s (inertialParam s (polyEps c p) (polyQ a q))
          (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁)
        atTop (𝓝 (Optimization.minNormMinimizer f)) ∧
      ((fun k : ℕ ↦
          Optimization.tikhonovQuadObj f (polyEps c p k)
            (doubleTikhonovX g s (inertialParam s (polyEps c p) (polyQ a q))
              (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁ k) -
          Optimization.tikhonovQuadObj f (polyEps c p k)
            (Optimization.tikhonovMin f (polyEps c p k))) =o[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p)) ∧
      ((fun k : ℕ ↦
          f (doubleTikhonovX g s (inertialParam s (polyEps c p) (polyQ a q))
              (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁ k) -
            f (Optimization.minNormMinimizer f)) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p)) ∧
      ((fun k : ℕ ↦
          f (doubleTikhonovY g s (inertialParam s (polyEps c p) (polyQ a q))
              (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁ k) -
            f (Optimization.minNormMinimizer f)) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p)) ∧
      ((fun k : ℕ ↦
          doubleTikhonovX g s (inertialParam s (polyEps c p) (polyQ a q))
            (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁ k -
          doubleTikhonovX g s (inertialParam s (polyEps c p) (polyQ a q))
            (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁ (k - 1)) =o[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p / 2)) ∧
      ((fun k : ℕ ↦
          doubleTikhonovX g s (inertialParam s (polyEps c p) (polyQ a q))
            (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁ k -
          doubleTikhonovY g s (inertialParam s (polyEps c p) (polyQ a q))
            (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁ k) =o[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p / 2)) ∧
      ((fun k : ℕ ↦
          g (doubleTikhonovX g s (inertialParam s (polyEps c p) (polyQ a q))
            (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁ k)) =o[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p / 2)) ∧
      ((fun k : ℕ ↦
          g (doubleTikhonovY g s (inertialParam s (polyEps c p) (polyQ a q))
            (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁ k)) =o[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p / 2)) := by
  have hS := satisfiesStepCondition_polyEps hf_smooth.nonneg hs_pos hLs hc hp_pos
  obtain ⟨k₂, hk₂, hQ⟩ := exists_satisfiesQCondition_poly_of_lt_one hs_pos ha hq_pos hq_lt hc hp_pos
  have hqε_bdd := bddAbove_poly_ratio ha hc q p (k₂ + 1)
  have hqε_mono :=
    (monotoneOn_poly_sq_mul_eps ha hc hp_lt).mono (Set.Ici_subset_Ici.mpr hk₂)
  have hqε_top := tendsto_poly_sq_mul_eps_atTop ha hc hp_lt
  have hε_diff := tendsto_poly_q_eps_diff_zero ha hq_lt hc hp_pos
  obtain ⟨hx_tend, hxy, hy_tend, hobj, hfx, hfy, hxdiff, hgx, hgy⟩ :=
    strongConvergence x₀ x₁ hf_conv hf_smooth hf_argmin (fun _ hk ↦ polyEps_pos hc p hk)
      (antitoneOn_polyEps hc.le hp_pos.le) (tendsto_polyEps_zero c hp_pos) hS hQ hqε_bdd
      hqε_mono hqε_top hε_diff
  exact ⟨hx_tend, hy_tend, (isLittleO_polyEps_iff_rpow_neg hc).mp hobj,
    (isBigO_polyEps_iff_rpow_neg hc).mp hfx, (isBigO_polyEps_iff_rpow_neg hc).mp hfy,
    (isLittleO_sqrt_polyEps_iff_rpow_neg_div_two hc).mp hxdiff,
    (isLittleO_sqrt_polyEps_iff_rpow_neg_div_two hc).mp hxy,
    (isLittleO_sqrt_polyEps_iff_rpow_neg_div_two hc).mp hgx,
    (isLittleO_sqrt_polyEps_iff_rpow_neg_div_two hc).mp hgy⟩

/-- Strong convergence and polynomial convergence rates for the general double Tikhonov algorithm
with $\varepsilon_k = c / k^p$, $q_k = a k^q$, $0 < L$, $s \in (0, 1 / L)$, $0 < a$, $0 < q < 1$,
$0 < c$, and $0 < p < 2 q$: both $(x_k)$ and $(y_k)$ converge strongly to
`Optimization.minNormMinimizer f`, with $f_k(x_k) - f_k(\bar{x}_k) = o(k^{-p})$,
$f(x_k) - \min f = \mathcal{O}(k^{-p})$, $f(y_k) - \min f = \mathcal{O}(k^{-p})$,
$\|x_k - x_{k-1}\| = o(k^{-p/2})$, $\|x_k - y_k\| = o(k^{-p/2})$,
$\|\nabla f(x_k)\| = o(k^{-p/2})$, and $\|\nabla f(y_k)\| = o(k^{-p/2})$. -/
theorem strongConvergence_intro_poly {f : H → ℝ} {g : H → H} {L s a q c p : ℝ} (x₀ x₁ : H)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f g)
    (hf_argmin : (Optimization.argminSet f).Nonempty) (hL : 0 < L) (hs : s ∈ Set.Ioo 0 (1 / L))
    (ha : 0 < a) (hq_pos : 0 < q) (hq_lt : q < 1) (hc : 0 < c) (hp_pos : 0 < p)
    (hp_lt : p < 2 * q) :
    Tendsto
        (doubleTikhonovX g s (inertialParam s (polyEps c p) (polyQ a q))
          (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁)
        atTop (𝓝 (Optimization.minNormMinimizer f)) ∧
      Tendsto
        (doubleTikhonovY g s (inertialParam s (polyEps c p) (polyQ a q))
          (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁)
        atTop (𝓝 (Optimization.minNormMinimizer f)) ∧
      ((fun k : ℕ ↦
          Optimization.tikhonovQuadObj f (polyEps c p k)
            (doubleTikhonovX g s (inertialParam s (polyEps c p) (polyQ a q))
              (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁ k) -
          Optimization.tikhonovQuadObj f (polyEps c p k)
            (Optimization.tikhonovMin f (polyEps c p k))) =o[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p)) ∧
      ((fun k : ℕ ↦
          f (doubleTikhonovX g s (inertialParam s (polyEps c p) (polyQ a q))
              (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁ k) -
            f (Optimization.minNormMinimizer f)) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p)) ∧
      ((fun k : ℕ ↦
          f (doubleTikhonovY g s (inertialParam s (polyEps c p) (polyQ a q))
              (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁ k) -
            f (Optimization.minNormMinimizer f)) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p)) ∧
      ((fun k : ℕ ↦
          doubleTikhonovX g s (inertialParam s (polyEps c p) (polyQ a q))
            (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁ k -
          doubleTikhonovX g s (inertialParam s (polyEps c p) (polyQ a q))
            (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁ (k - 1)) =o[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p / 2)) ∧
      ((fun k : ℕ ↦
          doubleTikhonovX g s (inertialParam s (polyEps c p) (polyQ a q))
            (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁ k -
          doubleTikhonovY g s (inertialParam s (polyEps c p) (polyQ a q))
            (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁ k) =o[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p / 2)) ∧
      ((fun k : ℕ ↦
          g (doubleTikhonovX g s (inertialParam s (polyEps c p) (polyQ a q))
            (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁ k)) =o[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p / 2)) ∧
      ((fun k : ℕ ↦
          g (doubleTikhonovY g s (inertialParam s (polyEps c p) (polyQ a q))
            (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁ k)) =o[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p / 2)) := by
  have hLs : L * s < 1 := by
    simpa [mul_comm] using (lt_div_iff₀ hL).mp hs.2
  exact strongConvergence_general_poly x₀ x₁ hf_conv hf_smooth hf_argmin hs.1 hLs ha hq_pos hq_lt
    hc hp_pos hp_lt

/-- Strong convergence and polynomial convergence rates for the explicit polynomial-parameter
algorithm (`polyDoubleTikhonovX`, `polyDoubleTikhonovY` with repaired `(Cp)`) when `f` is convex on
`Set.univ` with `L`-Lipschitz gradient `g` and nonempty `argminSet f`, `0 < s`, `L * s < 1`,
`0 < a`, `0 < q < 1`, `0 < c`, and `0 < p < 2 * q`. -/
theorem strongConvergence_poly {f : H → ℝ} {g : H → H} {L s a q c p : ℝ} (x₀ x₁ : H)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f g)
    (hf_argmin : (Optimization.argminSet f).Nonempty) (hs_pos : 0 < s) (hLs : L * s < 1)
    (ha : 0 < a) (hq_pos : 0 < q) (hq_lt : q < 1) (hc : 0 < c) (hp_pos : 0 < p)
    (hp_lt : p < 2 * q) :
    Tendsto (polyDoubleTikhonovX g s a q c p x₀ x₁) atTop (𝓝 (Optimization.minNormMinimizer f)) ∧
      Tendsto (polyDoubleTikhonovY g s a q c p x₀ x₁) atTop (𝓝 (Optimization.minNormMinimizer f)) ∧
      ((fun k : ℕ ↦
          Optimization.tikhonovQuadObj f (polyEps c p k) (polyDoubleTikhonovX g s a q c p x₀ x₁ k) -
          Optimization.tikhonovQuadObj f (polyEps c p k)
            (Optimization.tikhonovMin f (polyEps c p k))) =o[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p)) ∧
      ((fun k : ℕ ↦ f (polyDoubleTikhonovX g s a q c p x₀ x₁ k) -
          f (Optimization.minNormMinimizer f)) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p)) ∧
      ((fun k : ℕ ↦ f (polyDoubleTikhonovY g s a q c p x₀ x₁ k) -
          f (Optimization.minNormMinimizer f)) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p)) ∧
      ((fun k : ℕ ↦ polyDoubleTikhonovX g s a q c p x₀ x₁ k -
          polyDoubleTikhonovX g s a q c p x₀ x₁ (k - 1)) =o[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p / 2)) ∧
      ((fun k : ℕ ↦ polyDoubleTikhonovX g s a q c p x₀ x₁ k -
          polyDoubleTikhonovY g s a q c p x₀ x₁ k) =o[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p / 2)) ∧
      ((fun k : ℕ ↦ g (polyDoubleTikhonovX g s a q c p x₀ x₁ k)) =o[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p / 2)) ∧
      ((fun k : ℕ ↦ g (polyDoubleTikhonovY g s a q c p x₀ x₁ k)) =o[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p / 2)) := by
  have hx_eq :
      polyDoubleTikhonovX g s a q c p x₀ x₁ =
        doubleTikhonovX g s (inertialParam s (polyEps c p) (polyQ a q))
          (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁ :=
    funext fun k ↦ polyDoubleTikhonovX_eq_doubleTikhonovX g x₀ x₁ hs_pos ha hc hp_pos k
  have hy_eq :
      polyDoubleTikhonovY g s a q c p x₀ x₁ =
        doubleTikhonovY g s (inertialParam s (polyEps c p) (polyQ a q))
          (tikhonovParamC s (polyEps c p) (polyQ a q)) (polyEps c p) x₀ x₁ :=
    funext fun k ↦ polyDoubleTikhonovY_eq_doubleTikhonovY g x₀ x₁ hs_pos ha hc hp_pos k
  rw [hx_eq, hy_eq]
  exact strongConvergence_general_poly x₀ x₁ hf_conv hf_smooth hf_argmin hs_pos hLs ha hq_pos hq_lt
    hc hp_pos hp_lt

/-- Variant of `strongConvergence_poly` written directly for `0 < L` and `s ∈ Set.Ioo 0 (1 / L)`. -/
theorem strongConvergence_poly_Ioo {f : H → ℝ} {g : H → H} {L s a q c p : ℝ} (x₀ x₁ : H)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f g)
    (hf_argmin : (Optimization.argminSet f).Nonempty) (hL : 0 < L) (hs : s ∈ Set.Ioo 0 (1 / L))
    (ha : 0 < a) (hq_pos : 0 < q) (hq_lt : q < 1) (hc : 0 < c) (hp_pos : 0 < p)
    (hp_lt : p < 2 * q) :
    Tendsto (polyDoubleTikhonovX g s a q c p x₀ x₁) atTop (𝓝 (Optimization.minNormMinimizer f)) ∧
      Tendsto (polyDoubleTikhonovY g s a q c p x₀ x₁) atTop (𝓝 (Optimization.minNormMinimizer f)) ∧
      ((fun k : ℕ ↦
          Optimization.tikhonovQuadObj f (polyEps c p k) (polyDoubleTikhonovX g s a q c p x₀ x₁ k) -
          Optimization.tikhonovQuadObj f (polyEps c p k)
            (Optimization.tikhonovMin f (polyEps c p k))) =o[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p)) ∧
      ((fun k : ℕ ↦ f (polyDoubleTikhonovX g s a q c p x₀ x₁ k) -
          f (Optimization.minNormMinimizer f)) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p)) ∧
      ((fun k : ℕ ↦ f (polyDoubleTikhonovY g s a q c p x₀ x₁ k) -
          f (Optimization.minNormMinimizer f)) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p)) ∧
      ((fun k : ℕ ↦ polyDoubleTikhonovX g s a q c p x₀ x₁ k -
          polyDoubleTikhonovX g s a q c p x₀ x₁ (k - 1)) =o[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p / 2)) ∧
      ((fun k : ℕ ↦ polyDoubleTikhonovX g s a q c p x₀ x₁ k -
          polyDoubleTikhonovY g s a q c p x₀ x₁ k) =o[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p / 2)) ∧
      ((fun k : ℕ ↦ g (polyDoubleTikhonovX g s a q c p x₀ x₁ k)) =o[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p / 2)) ∧
      ((fun k : ℕ ↦ g (polyDoubleTikhonovY g s a q c p x₀ x₁ k)) =o[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p / 2)) := by
  have hLs : L * s < 1 := by
    simpa [mul_comm] using (lt_div_iff₀ hL).mp hs.2
  exact strongConvergence_poly x₀ x₁ hf_conv hf_smooth hf_argmin hs.1 hLs ha hq_pos hq_lt hc
    hp_pos hp_lt

/-- Strong convergence `polyDoubleTikhonovX g s a q c p x₀ x₁ → minNormMinimizer f`. -/
theorem tendsto_polyDoubleTikhonovX_minNormMinimizer {f : H → ℝ} {g : H → H}
    {L s a q c p : ℝ} (x₀ x₁ : H) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hf_argmin : (Optimization.argminSet f).Nonempty)
    (hs_pos : 0 < s) (hLs : L * s < 1) (ha : 0 < a) (hq_pos : 0 < q) (hq_lt : q < 1)
    (hc : 0 < c) (hp_pos : 0 < p) (hp_lt : p < 2 * q) :
    Tendsto (polyDoubleTikhonovX g s a q c p x₀ x₁) atTop (𝓝 (Optimization.minNormMinimizer f)) :=
  (strongConvergence_poly x₀ x₁ hf_conv hf_smooth hf_argmin hs_pos hLs ha hq_pos hq_lt hc
    hp_pos hp_lt).1

/-- Strong convergence `polyDoubleTikhonovY g s a q c p x₀ x₁ → minNormMinimizer f`. -/
theorem tendsto_polyDoubleTikhonovY_minNormMinimizer {f : H → ℝ} {g : H → H}
    {L s a q c p : ℝ} (x₀ x₁ : H) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hf_argmin : (Optimization.argminSet f).Nonempty)
    (hs_pos : 0 < s) (hLs : L * s < 1) (ha : 0 < a) (hq_pos : 0 < q) (hq_lt : q < 1)
    (hc : 0 < c) (hp_pos : 0 < p) (hp_lt : p < 2 * q) :
    Tendsto (polyDoubleTikhonovY g s a q c p x₀ x₁) atTop (𝓝 (Optimization.minNormMinimizer f)) :=
  (strongConvergence_poly x₀ x₁ hf_conv hf_smooth hf_argmin hs_pos hLs ha hq_pos hq_lt hc
    hp_pos hp_lt).2.1

/-- Regularized energy estimate $f_k(x_k) - f_k(\bar{x}_k) = o(k^{-p})$ for
`polyDoubleTikhonovX`. -/
theorem isLittleO_tikhonovQuadObj_polyDoubleTikhonovX {f : H → ℝ} {g : H → H}
    {L s a q c p : ℝ} (x₀ x₁ : H) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hf_argmin : (Optimization.argminSet f).Nonempty)
    (hs_pos : 0 < s) (hLs : L * s < 1) (ha : 0 < a) (hq_pos : 0 < q) (hq_lt : q < 1)
    (hc : 0 < c) (hp_pos : 0 < p) (hp_lt : p < 2 * q) :
    (fun k : ℕ ↦
        Optimization.tikhonovQuadObj f (polyEps c p k) (polyDoubleTikhonovX g s a q c p x₀ x₁ k) -
          Optimization.tikhonovQuadObj f (polyEps c p k)
            (Optimization.tikhonovMin f (polyEps c p k))) =o[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-p) :=
  (strongConvergence_poly x₀ x₁ hf_conv hf_smooth hf_argmin hs_pos hLs ha hq_pos hq_lt hc
    hp_pos hp_lt).2.2.1

/-- Potential energy rate $f(x_k) - f(x^*) = \mathcal{O}(k^{-p})$ for `polyDoubleTikhonovX`. -/
theorem isBigO_sub_min_polyDoubleTikhonovX {f : H → ℝ} {g : H → H}
    {L s a q c p : ℝ} (x₀ x₁ : H) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hf_argmin : (Optimization.argminSet f).Nonempty)
    (hs_pos : 0 < s) (hLs : L * s < 1) (ha : 0 < a) (hq_pos : 0 < q) (hq_lt : q < 1)
    (hc : 0 < c) (hp_pos : 0 < p) (hp_lt : p < 2 * q) :
    (fun k : ℕ ↦ f (polyDoubleTikhonovX g s a q c p x₀ x₁ k) -
        f (Optimization.minNormMinimizer f)) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-p) :=
  (strongConvergence_poly x₀ x₁ hf_conv hf_smooth hf_argmin hs_pos hLs ha hq_pos hq_lt hc
    hp_pos hp_lt).2.2.2.1

/-- Potential energy rate $f(y_k) - f(x^*) = \mathcal{O}(k^{-p})$ for `polyDoubleTikhonovY`. -/
theorem isBigO_sub_min_polyDoubleTikhonovY {f : H → ℝ} {g : H → H}
    {L s a q c p : ℝ} (x₀ x₁ : H) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hf_argmin : (Optimization.argminSet f).Nonempty)
    (hs_pos : 0 < s) (hLs : L * s < 1) (ha : 0 < a) (hq_pos : 0 < q) (hq_lt : q < 1)
    (hc : 0 < c) (hp_pos : 0 < p) (hp_lt : p < 2 * q) :
    (fun k : ℕ ↦ f (polyDoubleTikhonovY g s a q c p x₀ x₁ k) -
        f (Optimization.minNormMinimizer f)) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-p) :=
  (strongConvergence_poly x₀ x₁ hf_conv hf_smooth hf_argmin hs_pos hLs ha hq_pos hq_lt hc
    hp_pos hp_lt).2.2.2.2.1

/-- Discrete velocity rate $x_k - x_{k-1} = o(k^{-p/2})$ for `polyDoubleTikhonovX`. -/
theorem isLittleO_polyDoubleTikhonovX_sub_prev {f : H → ℝ} {g : H → H}
    {L s a q c p : ℝ} (x₀ x₁ : H) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hf_argmin : (Optimization.argminSet f).Nonempty)
    (hs_pos : 0 < s) (hLs : L * s < 1) (ha : 0 < a) (hq_pos : 0 < q) (hq_lt : q < 1)
    (hc : 0 < c) (hp_pos : 0 < p) (hp_lt : p < 2 * q) :
    (fun k : ℕ ↦ polyDoubleTikhonovX g s a q c p x₀ x₁ k -
        polyDoubleTikhonovX g s a q c p x₀ x₁ (k - 1)) =o[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-p / 2) :=
  (strongConvergence_poly x₀ x₁ hf_conv hf_smooth hf_argmin hs_pos hLs ha hq_pos hq_lt hc
    hp_pos hp_lt).2.2.2.2.2.1

/-- Extrapolation step difference rate $x_k - y_k = o(k^{-p/2})$ between `polyDoubleTikhonovX`
and `polyDoubleTikhonovY`. -/
theorem isLittleO_polyDoubleTikhonovX_sub_Y {f : H → ℝ} {g : H → H}
    {L s a q c p : ℝ} (x₀ x₁ : H) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hf_argmin : (Optimization.argminSet f).Nonempty)
    (hs_pos : 0 < s) (hLs : L * s < 1) (ha : 0 < a) (hq_pos : 0 < q) (hq_lt : q < 1)
    (hc : 0 < c) (hp_pos : 0 < p) (hp_lt : p < 2 * q) :
    (fun k : ℕ ↦ polyDoubleTikhonovX g s a q c p x₀ x₁ k -
        polyDoubleTikhonovY g s a q c p x₀ x₁ k) =o[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-p / 2) :=
  (strongConvergence_poly x₀ x₁ hf_conv hf_smooth hf_argmin hs_pos hLs ha hq_pos hq_lt hc
    hp_pos hp_lt).2.2.2.2.2.2.1

/-- Gradient decay rate $g(x_k) = o(k^{-p/2})$ along `polyDoubleTikhonovX`. -/
theorem isLittleO_grad_polyDoubleTikhonovX {f : H → ℝ} {g : H → H}
    {L s a q c p : ℝ} (x₀ x₁ : H) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hf_argmin : (Optimization.argminSet f).Nonempty)
    (hs_pos : 0 < s) (hLs : L * s < 1) (ha : 0 < a) (hq_pos : 0 < q) (hq_lt : q < 1)
    (hc : 0 < c) (hp_pos : 0 < p) (hp_lt : p < 2 * q) :
    (fun k : ℕ ↦ g (polyDoubleTikhonovX g s a q c p x₀ x₁ k)) =o[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-p / 2) :=
  (strongConvergence_poly x₀ x₁ hf_conv hf_smooth hf_argmin hs_pos hLs ha hq_pos hq_lt hc
    hp_pos hp_lt).2.2.2.2.2.2.2.1

/-- Gradient decay rate $g(y_k) = o(k^{-p/2})$ along `polyDoubleTikhonovY`. -/
theorem isLittleO_grad_polyDoubleTikhonovY {f : H → ℝ} {g : H → H}
    {L s a q c p : ℝ} (x₀ x₁ : H) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hf_argmin : (Optimization.argminSet f).Nonempty)
    (hs_pos : 0 < s) (hLs : L * s < 1) (ha : 0 < a) (hq_pos : 0 < q) (hq_lt : q < 1)
    (hc : 0 < c) (hp_pos : 0 < p) (hp_lt : p < 2 * q) :
    (fun k : ℕ ↦ g (polyDoubleTikhonovY g s a q c p x₀ x₁ k)) =o[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-p / 2) :=
  (strongConvergence_poly x₀ x₁ hf_conv hf_smooth hf_argmin hs_pos hLs ha hq_pos hq_lt hc
    hp_pos hp_lt).2.2.2.2.2.2.2.2

end PolynomialStrongConvergence

/-! ### 4. Concrete Planar Quadratic End-to-End Convergence Witnesses -/

section PlanarQuadraticConvergence

/-- End-to-end strong convergence and $\mathcal{O}(k^{-3/2})$ / $o(k^{-3/4})$ rates for the planar
quadratic objective $f(x, y) = (\alpha x + \beta y)^2$ (`α ≠ 0`, `β ≠ 0`) with $q = 4 / 5$,
$p = 3 / 2$, and starting points $x_0 = (1, -1)$, $x_1 = (-1, 1)$: the global minimizer set is a
nontrivial proper line containing `(1, -α / β)` and excluding `(1, 0)`, while `(x_k)` and `(y_k)`
converge strongly to the minimal-norm solution `0`. -/
theorem tendsto_polyDoubleTikhonov_planarQuad {α β s a c : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hs_pos : 0 < s) (hLs : 2 * (α ^ 2 + β ^ 2) * s < 1) (ha : 0 < a) (hc : 0 < c) :
    let f := planarQuadObj α β
    let g := planarQuadGrad α β
    let x := polyDoubleTikhonovX g s a (4 / 5) c (3 / 2) !₂[(1 : ℝ), -1] !₂[(-1 : ℝ), 1]
    let y := polyDoubleTikhonovY g s a (4 / 5) c (3 / 2) !₂[(1 : ℝ), -1] !₂[(-1 : ℝ), 1]
    (!₂[(1 : ℝ), -(α / β)] ∈ Optimization.argminSet f ∧
        (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∉ Optimization.argminSet f) ∧
      Tendsto x atTop (𝓝 0) ∧
      Tendsto y atTop (𝓝 0) ∧
      ((fun k : ℕ ↦ f (x k)) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      ((fun k : ℕ ↦ f (y k)) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      ((fun k : ℕ ↦ x k - x (k - 1)) =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-(3 / 4 : ℝ))) ∧
      ((fun k : ℕ ↦ g (x k)) =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-(3 / 4 : ℝ))) ∧
      ((fun k : ℕ ↦ g (y k)) =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-(3 / 4 : ℝ))) := by
  dsimp only
  have hmem : !₂[(1 : ℝ), -(α / β)] ∈ Optimization.argminSet (planarQuadObj α β) := by
    rw [mem_argminSet_planarQuadObj_iff hβ]
    simp
  have hnot_mem : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∉
      Optimization.argminSet (planarQuadObj α β) := by
    rw [mem_argminSet_planarQuadObj_iff hβ]
    simp [div_eq_zero_iff, hα, hβ]
  obtain ⟨hx_tend, hy_tend, _, hfx, hfy, hxdiff, _, hgx, hgy⟩ :=
    strongConvergence_poly !₂[(1 : ℝ), -1] !₂[(-1 : ℝ), 1] (convexOn_planarQuadObj α β)
      (hasLipschitzGrad_planarQuadObj α β) ⟨!₂[(1 : ℝ), -(α / β)], hmem⟩ hs_pos hLs ha
      (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1) hc
      (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2 * (4 / 5))
  rw [minNormMinimizer_planarQuadObj α β] at hx_tend hy_tend hfx hfy
  rw [planarQuadObj_zero] at hfx hfy
  simp only [sub_zero] at hfx hfy
  rw [show -(3 / 2 : ℝ) / 2 = -(3 / 4 : ℝ) by norm_num] at hxdiff hgx hgy
  exact ⟨⟨hmem, hnot_mem⟩, hx_tend, hy_tend, hfx, hfy, hxdiff, hgx, hgy⟩

/-- End-to-end strong convergence on `shiftedPlanarQuadObj 1 1 2`, whose global minimizer set is
the affine line $x_0 + x_1 = 2$ excluding the origin: starting from $x_0 = x_1 = (0, 0)$ with
$s = 1 / 8$, $a = 1$, $q = 4 / 5$, $c = 1$, and $p = 3 / 2$, both `(x_k)` and `(y_k)` converge
strongly to the nonzero minimal-norm solution `(1, 1)` with $\mathcal{O}(k^{-3/2})$ objective decay
and $o(k^{-3/4})$ discrete velocity and gradient decay. -/
theorem tendsto_polyDoubleTikhonov_shiftedPlanarQuad :
    let f := shiftedPlanarQuadObj 1 1 2
    let g := shiftedPlanarQuadGrad 1 1 2
    let xStar : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
    let x := polyDoubleTikhonovX g (1 / 8) 1 (4 / 5) 1 (3 / 2) 0 0
    let y := polyDoubleTikhonovY g (1 / 8) 1 (4 / 5) 1 (3 / 2) 0 0
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ Optimization.argminSet f ∧
      Optimization.minNormMinimizer f = xStar ∧
      xStar ≠ 0 ∧
      Tendsto x atTop (𝓝 xStar) ∧
      Tendsto y atTop (𝓝 xStar) ∧
      ((fun k : ℕ ↦ f (x k)) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      ((fun k : ℕ ↦ f (y k)) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      ((fun k : ℕ ↦ x k - x (k - 1)) =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-(3 / 4 : ℝ))) ∧
      ((fun k : ℕ ↦ g (x k)) =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-(3 / 4 : ℝ))) ∧
      ((fun k : ℕ ↦ g (y k)) =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-(3 / 4 : ℝ))) := by
  dsimp only
  set f := shiftedPlanarQuadObj 1 1 2
  set g := shiftedPlanarQuadGrad 1 1 2
  set xStar : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
  have hx0 : xStar 0 = (1 : ℝ) := rfl
  have hx1 : xStar 1 = (1 : ℝ) := rfl
  have h0_not : (0 : EuclideanSpace ℝ (Fin 2)) ∉ Optimization.argminSet f := by
    rw [mem_argminSet_shiftedPlanarQuadObj_iff one_ne_zero 2]
    simp
  have hxStar_mem : xStar ∈ Optimization.argminSet f := by
    rw [mem_argminSet_shiftedPlanarQuadObj_iff one_ne_zero 2, hx0, hx1]
    norm_num
  have hminNorm : Optimization.minNormMinimizer f = xStar := by
    rw [minNormMinimizer_shiftedPlanarQuadObj (by norm_num : (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 ≠ 0) 2,
      show (2 : ℝ) / ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) = 1 by norm_num, one_smul]
  have hxStar_ne : xStar ≠ 0 := by
    intro h0
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [hx0] at h00
    simp at h00
  have hsmooth : TauCeti.HasLipschitzGrad 4 f g :=
    (hasLipschitzGrad_shiftedPlanarQuadObj 1 1 2).mono (by norm_num)
  have hf_xStar : f xStar = 0 := by
    dsimp only [f]
    rw [shiftedPlanarQuadObj_def, hx0, hx1]
    norm_num
  obtain ⟨hx_tend, hy_tend, _, hfx, hfy, hxdiff, _, hgx, hgy⟩ :=
    strongConvergence_poly (0 : EuclideanSpace ℝ (Fin 2)) 0 (convexOn_shiftedPlanarQuadObj 1 1 2)
      hsmooth ⟨xStar, hxStar_mem⟩ (by norm_num : (0 : ℝ) < 1 / 8)
      (by norm_num : (4 : ℝ) * (1 / 8) < 1) zero_lt_one (by norm_num : (0 : ℝ) < 4 / 5)
      (by norm_num : (4 / 5 : ℝ) < 1) zero_lt_one (by norm_num : (0 : ℝ) < 3 / 2)
      (by norm_num : (3 / 2 : ℝ) < 2 * (4 / 5))
  rw [hminNorm] at hx_tend hy_tend hfx hfy
  dsimp only [f] at hf_xStar
  rw [hf_xStar] at hfx hfy
  simp only [sub_zero] at hfx hfy
  rw [show -(3 / 2 : ℝ) / 2 = -(3 / 4 : ℝ) by norm_num] at hxdiff hgx hgy
  exact ⟨h0_not, hminNorm, hxStar_ne, hx_tend, hy_tend, hfx, hfy, hxdiff, hgx, hgy⟩

end PlanarQuadraticConvergence

end Papers.arxiv_2308_05056
