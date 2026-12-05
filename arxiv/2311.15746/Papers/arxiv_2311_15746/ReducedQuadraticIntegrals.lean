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

public import Papers.arxiv_2311_15746.KeplerBoundedness
public import Papers.arxiv_2311_15746.QuadraticIntegralsConverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Reduced Three-Parameter Quadratic Integral, First Integrals `F₁`–`F₃`, and Typo Witness

Formalization of the reduced three-parameter quadratic integral at the end of Appendix A of
`heisenberg-motion.tex`:
- the reduced quadratic integral `\widetilde{F} = 4 F - 8 c_7 H = c_2 F_1 + c_3 F_2 + c_4 F_3`
  (`tildeA`, `tildeD`, `tildeB`, `tildeH`) and its algebraic reduction
  (`four_mul_appendixSolution_sub_eight_mul_cylHamiltonian`,
  `quadIntegralAnsatz_tilde_eq_linear_comb`);
- basis identifications and expanded Appendix A formulas for `firstIntegralF1`, `firstIntegralF2`,
  `firstIntegralF3` (`firstIntegralF1_eq_tildeBasis`, `firstIntegralF2_eq_tildeBasis`,
  `firstIntegralF3_eq_tildeBasis`, `firstIntegralF1_eq_expanded`, `firstIntegralF2_eq_expanded`,
  `firstIntegralF3_eq_expanded`);
- PDE verification (`tilde_satisfies_sys1_to_sys6`), Lie-derivative conservation along
  `cylKeplerField` (`fderiv_tildeAnsatz_cylKeplerField`, `fderiv_firstIntegralF1_cylKeplerField`,
  `fderiv_firstIntegralF2_cylKeplerField`, `fderiv_firstIntegralF3_cylKeplerField`), and a witness
  (`tildeDLiteralTypo_counterexample`) for the literal `c_3 x` discrepancy in `\widetilde{d}`.

## Main declarations

- `HeisenbergKepler.tildeA`, `HeisenbergKepler.tildeD`, `HeisenbergKepler.tildeB`,
  `HeisenbergKepler.tildeH`, `HeisenbergKepler.tildeDLiteralTypo`,
  `HeisenbergKepler.four_mul_appendixSolution_sub_eight_mul_cylHamiltonian`,
  `HeisenbergKepler.quadIntegralAnsatz_tilde_eq_linear_comb`,
  `HeisenbergKepler.firstIntegralF1_eq_tildeBasis`,
  `HeisenbergKepler.firstIntegralF2_eq_tildeBasis`,
  `HeisenbergKepler.firstIntegralF3_eq_tildeBasis`,
  `HeisenbergKepler.firstIntegralF1_eq_expanded`, `HeisenbergKepler.firstIntegralF2_eq_expanded`,
  `HeisenbergKepler.firstIntegralF3_eq_expanded`, `HeisenbergKepler.tilde_satisfies_sys1_to_sys6`,
  `HeisenbergKepler.fderiv_tildeAnsatz_cylKeplerField`,
  `HeisenbergKepler.fderiv_firstIntegralF1_cylKeplerField`,
  `HeisenbergKepler.fderiv_firstIntegralF2_cylKeplerField`,
  `HeisenbergKepler.fderiv_firstIntegralF3_cylKeplerField`,
  `HeisenbergKepler.tildeDLiteralTypo_counterexample`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`, Appendix
`\label{AppendixIntegrals}`):
- Reduced combination `\widetilde{F}` and basis integrals `F_1, F_2, F_3`: `tildeA`, `tildeD`,
  `tildeB`, `tildeH`, `four_mul_appendixSolution_sub_eight_mul_cylHamiltonian`,
  `quadIntegralAnsatz_tilde_eq_linear_comb`, `firstIntegralF1_eq_expanded`,
  `firstIntegralF2_eq_expanded`, `firstIntegralF3_eq_expanded`, `tilde_satisfies_sys1_to_sys6`,
  `fderiv_firstIntegralF1_cylKeplerField`, `fderiv_firstIntegralF2_cylKeplerField`,
  `fderiv_firstIntegralF3_cylKeplerField`.

## Formalization Notes

In `heisenberg-motion.tex` (`arXiv:2311.15746`, Appendix
`\label{AppendixIntegrals}`):
- In the reduced coefficient `\widetilde{d}`, the second term is printed as
  `c_3 x - \frac{4 c_2 z}{r}` rather than `c_3 r - \frac{4 c_2 z}{r}` (cf.
  `tildeDLiteralTypo_counterexample` and `tildeD`).
-/

@[expose] public section

namespace Papers.arxiv_2311_15746

namespace HeisenbergKepler

/-! ### Private Calculus Helpers -/

section PrivateSolutionHelpers

private lemma mul_sqrt_eq_rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x * √x = x ^ ((3 : ℝ) / 2) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hpos,
      Real.rpow_one]

private lemma partialDeriv_eq_of_hasDerivAt {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} {i : Fin n} {d : ℝ} (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t : ℝ ↦ f (x + t • Pi.single i 1)) d 0) :
    Dynamics.partialDeriv i f x = d := by
  rw [Dynamics.partialDeriv_apply]
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const _)
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • Pi.single i 1) := by
    simpa using hf.hasFDerivAt
  exact (hf0.comp_hasDerivAt (0 : ℝ) hl).unique hd

private lemma hasDerivAt_coord_add_smul {n : ℕ} (u v : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun t : ℝ ↦ (u + t • v) j) (v j) 0 := by
  rw [show (fun t : ℝ ↦ (u + t • v) j) = fun t ↦ u j + t * v j by funext t; simp [smul_eq_mul]]
  simpa using (hasDerivAt_const (0 : ℝ) (u j)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (v j))

private lemma differentiableAt_finCoord {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    DifferentiableAt ℝ (fun w : Fin n → ℝ ↦ w i) u :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).differentiableAt

private lemma differentiableAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hx : g x ≠ 0) : DifferentiableAt ℝ (fun y ↦ f y / g y) x := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hx)

end PrivateSolutionHelpers

/-! ### Reduced Three-Parameter Integral, First Integrals `F₁`–`F₃`, and Typo Witness -/

section ReducedIntegrals

/-- Reduced coefficient `\widetilde{a}(r, θ, z) = 2 z (2 c_4 z - c_2 \cos(2θ) + c_3 \sin(2θ))`
of `\widetilde{F}`. -/
noncomputable def tildeA (c2 c3 c4 : ℝ) (q : Fin 3 → ℝ) : ℝ :=
  2 * q 2 * (2 * c4 * q 2 - c2 * Real.cos (2 * q 1) + c3 * Real.sin (2 * q 1))

lemma tildeA_def (c2 c3 c4 : ℝ) (q : Fin 3 → ℝ) : tildeA c2 c3 c4 q =
    2 * q 2 * (2 * c4 * q 2 - c2 * Real.cos (2 * q 1) + c3 * Real.sin (2 * q 1)) := rfl

/-- Reduced coefficient `\widetilde{d}(r, θ, z)` of `\widetilde{F}` (repaired from the source's
literal `c_3 x` typo to `c_3 r`). -/
noncomputable def tildeD (c2 c3 c4 : ℝ) (q : Fin 3 → ℝ) : ℝ :=
  (c2 * q 0 + 4 * c3 * q 2 / q 0) * Real.cos (2 * q 1) -
    (c3 * q 0 - 4 * c2 * q 2 / q 0) * Real.sin (2 * q 1) - 4 * c4 * q 0 * q 2

lemma tildeD_def (c2 c3 c4 : ℝ) (q : Fin 3 → ℝ) : tildeD c2 c3 c4 q =
    (c2 * q 0 + 4 * c3 * q 2 / q 0) * Real.cos (2 * q 1) -
      (c3 * q 0 - 4 * c2 * q 2 / q 0) * Real.sin (2 * q 1) - 4 * c4 * q 0 * q 2 := rfl

/-- Reduced coefficient `\widetilde{b}(r, θ, z)` of `\widetilde{F}`. -/
noncomputable def tildeB (c2 c3 c4 : ℝ) (q : Fin 3 → ℝ) : ℝ :=
  ((-c3 * (q 0) ^ 2 + 2 * c2 * q 2) * Real.cos (2 * q 1) -
    (c2 * (q 0) ^ 2 + 2 * c3 * q 2) * Real.sin (2 * q 1) + c4 * ((q 0) ^ 4 + 4 * (q 2) ^ 2)) /
    (q 0) ^ 2

lemma tildeB_def (c2 c3 c4 : ℝ) (q : Fin 3 → ℝ) : tildeB c2 c3 c4 q =
    ((-c3 * (q 0) ^ 2 + 2 * c2 * q 2) * Real.cos (2 * q 1) - (c2 * (q 0) ^ 2 + 2 * c3 * q 2) *
      Real.sin (2 * q 1) + c4 * ((q 0) ^ 4 + 4 * (q 2) ^ 2)) / (q 0) ^ 2 := rfl

/-- Reduced coefficient `\widetilde{h}(r, θ, z)` of `\widetilde{F}`. -/
noncomputable def tildeH (k c2 c3 c4 : ℝ) (q : Fin 3 → ℝ) : ℝ :=
  (k / √((q 0) ^ 4 + 16 * (q 2) ^ 2)) *
    ((q 0) ^ 2 * (c3 * Real.cos (2 * q 1) + c2 * Real.sin (2 * q 1)) + 8 * c4 * (q 2) ^ 2)

lemma tildeH_def (k c2 c3 c4 : ℝ) (q : Fin 3 → ℝ) : tildeH k c2 c3 c4 q =
    (k / √((q 0) ^ 4 + 16 * (q 2) ^ 2)) *
      ((q 0) ^ 2 * (c3 * Real.cos (2 * q 1) + c2 * Real.sin (2 * q 1)) +
        8 * c4 * (q 2) ^ 2) := rfl

/-- Literal source form of `\widetilde{d}` preserving the `c_3 x` typo (`x = r \cos θ`). -/
noncomputable def tildeDLiteralTypo (c2 c3 c4 : ℝ) (q : Fin 3 → ℝ) : ℝ :=
  (c2 * q 0 + 4 * c3 * q 2 / q 0) * Real.cos (2 * q 1) -
    (c3 * (q 0 * Real.cos (q 1)) - 4 * c2 * q 2 / q 0) * Real.sin (2 * q 1) - 4 * c4 * q 0 * q 2

lemma tildeDLiteralTypo_def (c2 c3 c4 : ℝ) (q : Fin 3 → ℝ) : tildeDLiteralTypo c2 c3 c4 q =
    (c2 * q 0 + 4 * c3 * q 2 / q 0) * Real.cos (2 * q 1) - (c3 * (q 0 * Real.cos (q 1)) -
      4 * c2 * q 2 / q 0) * Real.sin (2 * q 1) - 4 * c4 * q 0 * q 2 := rfl

/-- Exact algebraic reduction `\widetilde{F} = 4 F - 8 c_7 H` (`c 6` stands for `c_7`) from the
appendix parameter solution at `ψ = 0, s = 0, c_1 = c_5 = c_6 = c_8 = c_9 = 0` (`c 0, c 4, c 5,
c 7, c 8 = 0`) to `(tildeA, tildeD, tildeB, tildeH)` in `(c_2, c_3, c_4)` (`c 1, c 2, c 3`). -/
theorem four_mul_appendixSolution_sub_eight_mul_cylHamiltonian (k : ℝ) {c : Fin 9 → ℝ}
    (hc0 : c 0 = 0) (hc4 : c 4 = 0) (hc5 : c 5 = 0) (hc7 : c 7 = 0) (hc8 : c 8 = 0)
    {u : Fin 5 → ℝ} (hr : u 0 ≠ 0) (hz : u 2 ≠ 0) :
    4 * quadIntegralAnsatz (integratedA (alphaParam c)) (integratedD (alphaParam c) (gammaParam 0))
          (integratedB (alphaParam c) (gammaParam 0) (omegaParam c 0)) (appendixH k c 0) u -
        8 * c 6 * cylHamiltonian k u =
      quadIntegralAnsatz (tildeA (c 1) (c 2) (c 3)) (tildeD (c 1) (c 2) (c 3))
        (tildeB (c 1) (c 2) (c 3)) (tildeH k (c 1) (c 2) (c 3)) u := by
  rw [quadIntegralAnsatz_def, quadIntegralAnsatz_def, integratedA_def, integratedD_def,
    integratedB_def, appendixH_def, appendixPhi_def, cylHamiltonian_def, tildeA_def, tildeD_def,
    tildeB_def, tildeH_def, alphaParam_eq_trigQuad, gammaParam_eq_trigQuad, omegaParam_eq_trigQuad]
  have hcfg2 : (![u 0, u 1, u 2] : Fin 3 → ℝ) 2 = u 2 := rfl
  simp only [cylConfig_apply, partialDeriv_trigQuad_zero, partialDeriv_trigQuad_one, trigQuad_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, hcfg2, hc0, hc4, hc5, hc7, hc8, Pi.zero_apply]
  have hsd : √((u 0) ^ 4 + 16 * (u 2) ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr
    (by have : 0 < (u 0) ^ 2 := sq_pos_of_ne_zero hr; positivity)
  field_simp [hr, hz, hsd]; ring

/-- Linear decomposition `\widetilde{F} = c_2 F_1 + c_3 F_2 + c_4 F_3` into the three quadratic
first integrals `firstIntegralF1`, `firstIntegralF2`, `firstIntegralF3`. -/
theorem quadIntegralAnsatz_tilde_eq_linear_comb (k c2 c3 c4 : ℝ) {u : Fin 5 → ℝ}
    (hr : u 0 ≠ 0) :
    quadIntegralAnsatz (tildeA c2 c3 c4) (tildeD c2 c3 c4) (tildeB c2 c3 c4)
        (tildeH k c2 c3 c4) u =
      c2 * firstIntegralF1 k u + c3 * firstIntegralF2 k u + c4 * firstIntegralF3 k u := by
  rw [quadIntegralAnsatz_def, tildeA_def, tildeD_def, tildeB_def, tildeH_def, firstIntegralF1_def,
    firstIntegralF2_def, firstIntegralF3_def]
  have hcfg2 : (![u 0, u 1, u 2] : Fin 3 → ℝ) 2 = u 2 := rfl
  simp only [cylConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hcfg2]
  have hsd : √((u 0) ^ 4 + 16 * (u 2) ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr
    (by have : 0 < (u 0) ^ 2 := sq_pos_of_ne_zero hr; positivity)
  field_simp [hr, hsd]; ring

/-- Specialization of `quadIntegralAnsatz_tilde_eq_linear_comb` at `(c_2, c_3, c_4) = (1, 0, 0)`
giving `firstIntegralF1`. -/
theorem firstIntegralF1_eq_tildeBasis (k : ℝ) {u : Fin 5 → ℝ} (hr : u 0 ≠ 0) :
    firstIntegralF1 k u =
      quadIntegralAnsatz (tildeA 1 0 0) (tildeD 1 0 0) (tildeB 1 0 0) (tildeH k 1 0 0) u := by
  rw [quadIntegralAnsatz_tilde_eq_linear_comb k 1 0 0 hr]; ring

/-- Specialization of `quadIntegralAnsatz_tilde_eq_linear_comb` at `(c_2, c_3, c_4) = (0, 1, 0)`
giving `firstIntegralF2`. -/
theorem firstIntegralF2_eq_tildeBasis (k : ℝ) {u : Fin 5 → ℝ} (hr : u 0 ≠ 0) :
    firstIntegralF2 k u =
      quadIntegralAnsatz (tildeA 0 1 0) (tildeD 0 1 0) (tildeB 0 1 0) (tildeH k 0 1 0) u := by
  rw [quadIntegralAnsatz_tilde_eq_linear_comb k 0 1 0 hr]; ring

/-- Specialization of `quadIntegralAnsatz_tilde_eq_linear_comb` at `(c_2, c_3, c_4) = (0, 0, 1)`
giving `firstIntegralF3`. -/
theorem firstIntegralF3_eq_tildeBasis (k : ℝ) {u : Fin 5 → ℝ} (hr : u 0 ≠ 0) :
    firstIntegralF3 k u =
      quadIntegralAnsatz (tildeA 0 0 1) (tildeD 0 0 1) (tildeB 0 0 1) (tildeH k 0 0 1) u := by
  rw [quadIntegralAnsatz_tilde_eq_linear_comb k 0 0 1 hr]; ring

/-- Expanded Appendix A expression for `firstIntegralF1`. -/
theorem firstIntegralF1_eq_expanded (k : ℝ) (u : Fin 5 → ℝ) : firstIntegralF1 k u =
    (u 3 * u 4 * u 0 - 2 * (u 3) ^ 2 * u 2 + 2 * (u 4) ^ 2 * u 2 / (u 0) ^ 2) * Real.cos (2 * u 1) +
      (-(u 4) ^ 2 + 4 * u 3 * u 4 * u 2 / u 0 +
          k * (u 0) ^ 2 / √((u 0) ^ 4 + 16 * (u 2) ^ 2)) * Real.sin (2 * u 1) := by
  rw [firstIntegralF1_def]; ring

/-- Expanded Appendix A expression for `firstIntegralF2`. -/
theorem firstIntegralF2_eq_expanded (k : ℝ) (u : Fin 5 → ℝ) : firstIntegralF2 k u =
    -(u 3 * u 4 * u 0 - 2 * (u 3) ^ 2 * u 2 + 2 * (u 4) ^ 2 * u 2 / (u 0) ^ 2) *
        Real.sin (2 * u 1) +
      (-(u 4) ^ 2 + 4 * u 3 * u 4 * u 2 / u 0 +
          k * (u 0) ^ 2 / √((u 0) ^ 4 + 16 * (u 2) ^ 2)) * Real.cos (2 * u 1) := by
  rw [firstIntegralF2_def]; ring

/-- Expanded Appendix A expression for `firstIntegralF3`. -/
theorem firstIntegralF3_eq_expanded (k : ℝ) {u : Fin 5 → ℝ} (hr : u 0 ≠ 0) :
    firstIntegralF3 k u = 4 * (u 2) ^ 2 * (u 3) ^ 2 - 4 * u 0 * u 2 * u 3 * u 4 +
      ((u 0) ^ 4 + 4 * (u 2) ^ 2) / (u 0) ^ 2 * (u 4) ^ 2 +
      8 * k * (u 2) ^ 2 / √((u 0) ^ 4 + 16 * (u 2) ^ 2) := by
  rw [firstIntegralF3_def]; field_simp [hr]; ring

private lemma differentiableAt_tildeH (k c2 c3 c4 : ℝ) {q : Fin 3 → ℝ} (hr : q 0 ≠ 0) :
    DifferentiableAt ℝ (tildeH k c2 c3 c4) q := by
  have h0 := differentiableAt_finCoord q 0; have h1 := differentiableAt_finCoord q 1
  have h2 := differentiableAt_finCoord q 2
  have hDpos : 0 < (q 0) ^ 4 + 16 * (q 2) ^ 2 := by
    have : 0 < (q 0) ^ 2 := sq_pos_of_ne_zero hr; positivity
  exact (differentiableAt_fun_div (differentiableAt_const k)
    (((h0.fun_pow 4).fun_add ((h2.fun_pow 2).const_mul 16)).sqrt hDpos.ne')
    (Real.sqrt_ne_zero'.mpr hDpos)).fun_mul (((h0.fun_pow 2).fun_mul
    (((Real.differentiableAt_cos.comp q (h1.const_mul 2)).const_mul c3).fun_add
      ((Real.differentiableAt_sin.comp q (h1.const_mul 2)).const_mul c2))).fun_add
    ((h2.fun_pow 2).const_mul (8 * c4)))

private lemma partialDeriv_tildeH (k c2 c3 c4 : ℝ) {q : Fin 3 → ℝ} (hr : q 0 ≠ 0) :
    let D := q 0 ^ 4 + 16 * q 2 ^ 2
    let P := q 0 ^ 2 * (c3 * Real.cos (2 * q 1) + c2 * Real.sin (2 * q 1)) + 8 * c4 * q 2 ^ 2
    let P0 := 2 * q 0 * (c3 * Real.cos (2 * q 1) + c2 * Real.sin (2 * q 1))
    let P1 := 2 * q 0 ^ 2 * (-c3 * Real.sin (2 * q 1) + c2 * Real.cos (2 * q 1))
    let P2 := 16 * c4 * q 2
    Dynamics.partialDeriv 0 (tildeH k c2 c3 c4) q = k * (D * P0 - 2 * q 0 ^ 3 * P) / (D * √D) ∧
      Dynamics.partialDeriv 1 (tildeH k c2 c3 c4) q = k * P1 / √D ∧
      Dynamics.partialDeriv 2 (tildeH k c2 c3 c4) q = k * (D * P2 - 16 * q 2 * P) / (D * √D) := by
  intro D P P0 P1 P2
  have hDpos : 0 < D := by have : 0 < q 0 ^ 2 := sq_pos_of_ne_zero hr; positivity
  have hsne : √D ≠ 0 := Real.sqrt_ne_zero'.mpr hDpos
  have hsq : √D ^ 2 = D := Real.sq_sqrt hDpos.le
  have hdiff := differentiableAt_tildeH k c2 c3 c4 hr
  have hline : ∀ i : Fin 3, Dynamics.partialDeriv i (tildeH k c2 c3 c4) q =
      (-k * ((4 * q 0 ^ 3 * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) 0 +
        32 * q 2 * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) 2) / (2 * √D)) / D) * P +
        (k / √D) * (P0 * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) 0 + P1 * (Pi.single i (1 : ℝ) :
          Fin 3 → ℝ) 1 + P2 * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) 2) := fun i ↦ by
    let e : Fin 3 → ℝ := Pi.single i 1
    have h0 := hasDerivAt_coord_add_smul q e 0; have h1 := hasDerivAt_coord_add_smul q e 1
    have h2 := hasDerivAt_coord_add_smul q e 2
    have hfrac := (hasDerivAt_const (0 : ℝ) k).fun_div (HasDerivAt.sqrt
      (f := fun t : ℝ ↦ (q + t • e) 0 ^ 4 + 16 * (q + t • e) 2 ^ 2)
      ((h0.fun_pow 4).fun_add ((h2.fun_pow 2).const_mul 16)) (by simpa using hDpos.ne'))
      (by simpa using hsne)
    have hnum := ((h0.fun_pow 2).fun_mul (((h1.const_mul 2).cos.const_mul c3).fun_add
      ((h1.const_mul 2).sin.const_mul c2))).fun_add ((h2.fun_pow 2).const_mul (8 * c4))
    refine partialDeriv_eq_of_hasDerivAt hdiff ((hfrac.fun_mul hnum).congr_deriv ?_)
    simp only [zero_smul, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one]
    dsimp only [D, P, P0, P1, P2]
    have hs2 : √(q 0 ^ 4 + 16 * q 2 ^ 2) ^ 2 = q 0 ^ 4 + 16 * q 2 ^ 2 := hsq
    field_simp [hsne, hDpos.ne']; rw [hs2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hline 0]; simp [Pi.single_eq_same]; field_simp [hsne, hDpos.ne']; ring
  · rw [hline 1]; simp [Pi.single_eq_same]; field_simp [hsne]
  · rw [hline 2]; simp [Pi.single_eq_same]; field_simp [hsne, hDpos.ne']; ring

/-- PDE verification for the reduced three-parameter coefficients: at every `q` with `q 0 ≠ 0`,
`tildeA`, `tildeD`, `tildeB`, and `tildeH` are differentiable and satisfy `(Sys1)`–`(Sys6)`. -/
theorem tilde_satisfies_sys1_to_sys6 (k c2 c3 c4 : ℝ) {q : Fin 3 → ℝ} (hr : q 0 ≠ 0) :
    DifferentiableAt ℝ (tildeA c2 c3 c4) q ∧ DifferentiableAt ℝ (tildeD c2 c3 c4) q ∧
      DifferentiableAt ℝ (tildeB c2 c3 c4) q ∧ DifferentiableAt ℝ (tildeH k c2 c3 c4) q ∧
      Dynamics.partialDeriv 0 (tildeA c2 c3 c4) q = 0 ∧
      2 * Dynamics.partialDeriv 1 (tildeA c2 c3 c4) q + (q 0) ^ 2 *
        (Dynamics.partialDeriv 2 (tildeA c2 c3 c4) q +
          2 * Dynamics.partialDeriv 0 (tildeD c2 c3 c4) q) = 0 ∧
      4 * tildeA c2 c3 c4 q + (q 0) ^ 3 * Dynamics.partialDeriv 2 (tildeD c2 c3 c4) q +
        2 * q 0 * (Dynamics.partialDeriv 1 (tildeD c2 c3 c4) q +
          (q 0) ^ 2 * Dynamics.partialDeriv 0 (tildeB c2 c3 c4) q) = 0 ∧
      2 * tildeD c2 c3 c4 q + (q 0) ^ 3 * Dynamics.partialDeriv 2 (tildeB c2 c3 c4) q +
        2 * q 0 * Dynamics.partialDeriv 1 (tildeB c2 c3 c4) q = 0 ∧
      2 * (q 0) ^ 3 * (((q 0) ^ 4 + 16 * (q 2) ^ 2) ^ ((3 : ℝ) / 2)) *
          Dynamics.partialDeriv 0 (tildeH k c2 c3 c4) q -
        8 * k * (q 0) ^ 6 * tildeA c2 c3 c4 q - 16 * k * (q 0) ^ 5 * q 2 * tildeD c2 c3 c4 q = 0 ∧
      q 0 * (((q 0) ^ 4 + 16 * (q 2) ^ 2) ^ ((3 : ℝ) / 2)) * ((q 0) ^ 2 *
          Dynamics.partialDeriv 2 (tildeH k c2 c3 c4) q +
          2 * Dynamics.partialDeriv 1 (tildeH k c2 c3 c4) q) -
        4 * k * (q 0) ^ 6 * tildeD c2 c3 c4 q -
        32 * k * (q 0) ^ 5 * q 2 * tildeB c2 c3 c4 q = 0 := by
  let c' : Fin 9 → ℝ := ![0, c2, c3, c4, 0, 0, 0, 0, 0]
  have hop : {y : Fin 3 → ℝ | y 0 ≠ 0} ∈ nhds q :=
    (isOpen_ne.preimage (continuous_apply 0)).mem_nhds hr
  have hA_eq : tildeA c2 c3 c4 =ᶠ[nhds q] fun y ↦ 4 * integratedA (alphaParam c') y :=
    Filter.eventually_of_mem hop fun y _ ↦ by
      dsimp only; rw [tildeA_def, integratedA_def, alphaParam_def]; dsimp [c']; ring
  have hD_eq : tildeD c2 c3 c4 =ᶠ[nhds q]
      fun y ↦ 4 * integratedD (alphaParam c') (gammaParam 0) y :=
    Filter.eventually_of_mem hop fun y (hy : y 0 ≠ 0) ↦ by
      dsimp only; rw [tildeD_def, integratedD_def, alphaParam_eq_trigQuad, gammaParam_eq_trigQuad]
      simp only [partialDeriv_trigQuad_zero, partialDeriv_trigQuad_one, trigQuad_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
      dsimp [c']; field_simp [hy]; ring
  have hB_eq : tildeB c2 c3 c4 =ᶠ[nhds q]
      fun y ↦ 4 * integratedB (alphaParam c') (gammaParam 0) (omegaParam c' 0) y :=
    Filter.eventually_of_mem hop fun y (hy : y 0 ≠ 0) ↦ by
      dsimp only; rw [tildeB_def, integratedB_def, alphaParam_eq_trigQuad, gammaParam_eq_trigQuad,
        omegaParam_eq_trigQuad]
      simp only [partialDeriv_trigQuad_zero, partialDeriv_trigQuad_one, trigQuad_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
      dsimp [c']; field_simp [hy]; ring
  have hα3 : ContDiffAt ℝ 3 (alphaParam c') ![q 1, q 2] :=
    ((contDiff_alphaParam c').of_le (by simp)).contDiffAt
  have hγ2 : ContDiffAt ℝ 2 (gammaParam 0) ![q 1, q 2] :=
    ((contDiff_gammaParam 0).of_le (by simp)).contDiffAt
  have hdA_int := differentiableAt_integratedA (hα3.differentiableAt (by norm_num))
  have hdD_int := differentiableAt_integratedD hr (hα3.of_le (by norm_num))
    (hγ2.differentiableAt (by norm_num))
  have hdB_int := differentiableAt_integratedB hr hα3 hγ2
    ((contDiff_omegaParam c' 0).differentiable (by simp) _)
  have hpd_mul : ∀ {f : (Fin 3 → ℝ) → ℝ} (_ : DifferentiableAt ℝ f q) (i : Fin 3),
      Dynamics.partialDeriv i (fun y ↦ 4 * f y) q = 4 * Dynamics.partialDeriv i f q :=
    fun hf i ↦ by
      rw [Dynamics.partialDeriv_mul i (differentiableAt_const 4) hf,
        Dynamics.partialDeriv_const]; ring
  have hpdA : ∀ i, Dynamics.partialDeriv i (tildeA c2 c3 c4) q =
      4 * Dynamics.partialDeriv i (integratedA (alphaParam c')) q := fun i ↦ by
    rw [Dynamics.partialDeriv_congr_eventuallyEq i hA_eq, hpd_mul hdA_int i]
  have hpdD : ∀ i, Dynamics.partialDeriv i (tildeD c2 c3 c4) q =
      4 * Dynamics.partialDeriv i (integratedD (alphaParam c') (gammaParam 0)) q := fun i ↦ by
    rw [Dynamics.partialDeriv_congr_eventuallyEq i hD_eq, hpd_mul hdD_int i]
  have hpdB : ∀ i, Dynamics.partialDeriv i (tildeB c2 c3 c4) q =
      4 * Dynamics.partialDeriv i
        (integratedB (alphaParam c') (gammaParam 0) (omegaParam c' 0)) q := fun i ↦ by
    rw [Dynamics.partialDeriv_congr_eventuallyEq i hB_eq, hpd_mul hdB_int i]
  obtain ⟨hs1, hs2, hs3, hs4⟩ := param_satisfies_sys1_to_sys4 c' 0 hr
  obtain ⟨hH0, hH1, hH2⟩ := partialDeriv_tildeH k c2 c3 c4 hr
  have hDpos : 0 ≤ q 0 ^ 4 + 16 * q 2 ^ 2 := by positivity
  have hDne : q 0 ^ 4 + 16 * q 2 ^ 2 ≠ 0 := by
    have : 0 < q 0 ^ 2 := sq_pos_of_ne_zero hr; positivity
  have hsne : √(q 0 ^ 4 + 16 * q 2 ^ 2) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hDpos hDne.symm)
  refine ⟨(hdA_int.const_mul 4).congr_of_eventuallyEq hA_eq,
    (hdD_int.const_mul 4).congr_of_eventuallyEq hD_eq,
    (hdB_int.const_mul 4).congr_of_eventuallyEq hB_eq, differentiableAt_tildeH k c2 c3 c4 hr,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpdA 0, hs1, mul_zero]
  · rw [hpdA 1, hpdA 2, hpdD 0]; linear_combination 4 * hs2
  · rw [hA_eq.eq_of_nhds, hpdD 2, hpdD 1, hpdB 0]; linear_combination 4 * hs3
  · rw [hD_eq.eq_of_nhds, hpdB 2, hpdB 1]; linear_combination 4 * hs4
  · rw [hH0, tildeA_def, tildeD_def, ← mul_sqrt_eq_rpow_three_halves hDpos]
    field_simp [hr, hDne, hsne]; ring
  · rw [hH2, hH1, tildeD_def, tildeB_def, ← mul_sqrt_eq_rpow_three_halves hDpos]
    field_simp [hr, hDne, hsne]; ring

/-- PDE-derived conservation of the reduced quadratic integral along `cylKeplerField k` whenever
`u 0 ≠ 0`. -/
theorem fderiv_tildeAnsatz_cylKeplerField (k c2 c3 c4 : ℝ) {u : Fin 5 → ℝ} (hr : u 0 ≠ 0) :
    fderiv ℝ (quadIntegralAnsatz (tildeA c2 c3 c4) (tildeD c2 c3 c4) (tildeB c2 c3 c4)
        (tildeH k c2 c3 c4)) u (cylKeplerField k u) = 0 := by
  have hu : u = ![u 0, u 1, u 2, u 3, u 4] := by ext i; fin_cases i <;> rfl
  rw [hu]
  obtain ⟨hdA, hdD, hdB, hdH, hs1, hs2, hs3, hs4, hs5, hs6⟩ :=
    tilde_satisfies_sys1_to_sys6 k c2 c3 c4 (q := ![u 0, u 1, u 2]) hr
  exact (quadIntegralAnsatz_lieDeriv_eq_zero_iff_sys1_to_sys6 k hr hdA hdD hdB hdH).mpr
    ⟨hs1, hs2, hs3, hs4, hs5, hs6⟩ _ _

private lemma fderiv_cylKepler_of_tildeBasis (k c2 c3 c4 : ℝ) {F : (Fin 5 → ℝ) → ℝ}
    {u : Fin 5 → ℝ} (hr : u 0 ≠ 0)
    (heq : ∀ w : Fin 5 → ℝ, w 0 ≠ 0 → F w = quadIntegralAnsatz (tildeA c2 c3 c4)
      (tildeD c2 c3 c4) (tildeB c2 c3 c4) (tildeH k c2 c3 c4) w) :
    fderiv ℝ F u (cylKeplerField k u) = 0 := by
  have hev : F =ᶠ[nhds u] quadIntegralAnsatz (tildeA c2 c3 c4) (tildeD c2 c3 c4)
      (tildeB c2 c3 c4) (tildeH k c2 c3 c4) :=
    Filter.eventually_of_mem ((isOpen_ne.preimage (continuous_apply 0)).mem_nhds hr) heq
  rw [hev.fderiv_eq]
  exact fderiv_tildeAnsatz_cylKeplerField k c2 c3 c4 hr

/-- PDE-derived conservation of `firstIntegralF1 k` along `cylKeplerField k` for `u 0 ≠ 0`. -/
theorem fderiv_firstIntegralF1_cylKeplerField (k : ℝ) {u : Fin 5 → ℝ} (hr : u 0 ≠ 0) :
    fderiv ℝ (firstIntegralF1 k) u (cylKeplerField k u) = 0 :=
  fderiv_cylKepler_of_tildeBasis k 1 0 0 hr fun _ hw ↦ firstIntegralF1_eq_tildeBasis k hw

/-- PDE-derived conservation of `firstIntegralF2 k` along `cylKeplerField k` for `u 0 ≠ 0`. -/
theorem fderiv_firstIntegralF2_cylKeplerField (k : ℝ) {u : Fin 5 → ℝ} (hr : u 0 ≠ 0) :
    fderiv ℝ (firstIntegralF2 k) u (cylKeplerField k u) = 0 :=
  fderiv_cylKepler_of_tildeBasis k 0 1 0 hr fun _ hw ↦ firstIntegralF2_eq_tildeBasis k hw

/-- PDE-derived conservation of `firstIntegralF3 k` along `cylKeplerField k` for `u 0 ≠ 0`. -/
theorem fderiv_firstIntegralF3_cylKeplerField (k : ℝ) {u : Fin 5 → ℝ} (hr : u 0 ≠ 0) :
    fderiv ℝ (firstIntegralF3 k) u (cylKeplerField k u) = 0 :=
  fderiv_cylKepler_of_tildeBasis k 0 0 1 hr fun _ hw ↦ firstIntegralF3_eq_tildeBasis k hw

/-- Witness for the `c_3 x` typographical discrepancy in `\widetilde{d}`: replacing `c_3 r` with
`c_3 (r \cos θ)` (`tildeDLiteralTypo`) at `(c_2, c_3, c_4) = (0, 1, 0)` and `k = 1` disagrees with
`firstIntegralF2` at `![1, π/4, 0, 1, 1]` and fails to be conserved along `cylKeplerField 1` at
`![1, π/4, 0, 0, 1]`. -/
theorem tildeDLiteralTypo_counterexample :
    let u : Fin 5 → ℝ := ![1, Real.pi / 4, 0, 1, 1]
    quadIntegralAnsatz (tildeA 0 1 0) (tildeDLiteralTypo 0 1 0) (tildeB 0 1 0)
        (tildeH 1 0 1 0) u ≠ firstIntegralF2 1 u ∧
      ∃ pR pS : ℝ, fderiv ℝ (quadIntegralAnsatz (tildeA 0 1 0) (tildeDLiteralTypo 0 1 0)
          (tildeB 0 1 0) (tildeH 1 0 1 0)) ![1, Real.pi / 4, 0, pR, pS]
        (cylKeplerField 1 ![1, Real.pi / 4, 0, pR, pS]) ≠ 0 := by
  intro u
  have h24 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  have hsqrt : √2 ≠ 2 := fun h ↦ by
    have h2 := congrArg (· ^ 2) h; rw [Real.sq_sqrt (by norm_num)] at h2; norm_num at h2
  have hval : quadIntegralAnsatz (tildeA 0 1 0) (tildeDLiteralTypo 0 1 0) (tildeB 0 1 0)
      (tildeH 1 0 1 0) u ≠ firstIntegralF2 1 u := by
    rw [quadIntegralAnsatz_def, tildeA_def, tildeDLiteralTypo_def, tildeB_def, tildeH_def,
      firstIntegralF2_def]
    simp only [u, cylConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h24,
      Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four]
    norm_num; intro h; exact hsqrt (by linarith)
  refine ⟨hval, 0, 1, ?_⟩
  set q : Fin 3 → ℝ := ![1, Real.pi / 4, 0]
  have hq0 : q 0 ≠ 0 := by simp [q]
  obtain ⟨hdA, hdD, hdB, hdH, _, _, _, _, _, _⟩ := tilde_satisfies_sys1_to_sys6 1 0 1 0 hq0
  have hdD_typo : DifferentiableAt ℝ (tildeDLiteralTypo 0 1 0) q := by
    rw [show tildeDLiteralTypo 0 1 0 = fun y : Fin 3 → ℝ ↦
      (4 * y 2 / y 0) * Real.cos (2 * y 1) -
        (y 0 * Real.cos (y 1)) * Real.sin (2 * y 1) from funext fun y ↦ by
      rw [tildeDLiteralTypo_def]; ring]
    have h0 := differentiableAt_finCoord q 0; have h1 := differentiableAt_finCoord q 1
    have h2 := differentiableAt_finCoord q 2
    exact ((differentiableAt_fun_div (h2.const_mul 4) h0 hq0).fun_mul
      (Real.differentiableAt_cos.comp q (h1.const_mul 2))).fun_sub
      ((h0.fun_mul (Real.differentiableAt_cos.comp q h1)).fun_mul
        (Real.differentiableAt_sin.comp q (h1.const_mul 2)))
  have hlie_typo := lieDeriv_quadIntegralAnsatz_eq 1 hq0 hdA hdD_typo hdB hdH 0 1
  have hlie_true := lieDeriv_quadIntegralAnsatz_eq 1 hq0 hdA hdD hdB hdH 0 1
  have hzero_true : fderiv ℝ (quadIntegralAnsatz (tildeA 0 1 0) (tildeD 0 1 0) (tildeB 0 1 0)
      (tildeH 1 0 1 0)) ![q 0, q 1, q 2, 0, 1] (cylKeplerField 1 ![q 0, q 1, q 2, 0, 1]) = 0 :=
    fderiv_tildeAnsatz_cylKeplerField 1 0 1 0 hq0
  rw [hzero_true] at hlie_true
  simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h24,
    tildeDLiteralTypo_def, tildeD_def, tildeB_def, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_pi_div_four] at hlie_typo hlie_true ⊢
  intro h0; exact hsqrt (by linarith)

end ReducedIntegrals

end HeisenbergKepler

end Papers.arxiv_2311_15746
