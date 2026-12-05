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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2311_15746.KeplerModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Appendix A PDE Reduction and Successive Integration for the Heisenberg Kepler Problem

Formalization of the first half of Appendix A of
`heisenberg-motion.tex` (`arXiv:2311.15746`, Appendix
`\label{AppendixIntegrals}`):
- the quadratic momentum ansatz `quadIntegralAnsatz` and its exact equivalence with the six-PDE
  system `(Sys1)`–`(Sys6)` (`quadIntegralAnsatz_lieDeriv_eq_zero_iff_sys1_to_sys6`);
- successive integration of `(Sys1)`–`(Sys3)` into `integratedA`, `integratedD`, `integratedB`, the
  polynomial reduction of `(Sys4)` (`integrated_sys4_poly_identity`,
  `integrated_sys4_iff_coeffs_eq_zero`), and a counterexample witnessing the literal `\alpha_\theta`
  typographical discrepancy in the constant term of `(Sys4)`.

The second half of Appendix A (the 14-parameter family, `(Sys7)`–`(Sys8)` parameter necessity,
and reduced basis integrals `F₁`–`F₃`) resides in `QuadraticIntegralsFamily`,
`QuadraticIntegralsConverse`, and `ReducedQuadraticIntegrals`.

## Main declarations

- **Ansatz and PDE system**: `Papers.arxiv_2311_15746.HeisenbergKepler.cylConfig`,
  `Papers.arxiv_2311_15746.HeisenbergKepler.quadIntegralAnsatz`,
  `Papers.arxiv_2311_15746.HeisenbergKepler.lieDeriv_quadIntegralAnsatz_eq`,
  `Papers.arxiv_2311_15746.HeisenbergKepler.quadIntegralAnsatz_lieDeriv_eq_zero_iff_sys1_to_sys6`.
- **Successive integration**: `Papers.arxiv_2311_15746.HeisenbergKepler.integratedA`,
  `Papers.arxiv_2311_15746.HeisenbergKepler.integratedD`,
  `Papers.arxiv_2311_15746.HeisenbergKepler.integratedB`,
  `Papers.arxiv_2311_15746.HeisenbergKepler.differentiableAt_integratedA`,
  `Papers.arxiv_2311_15746.HeisenbergKepler.differentiableAt_integratedD`,
  `Papers.arxiv_2311_15746.HeisenbergKepler.differentiableAt_integratedB`,
  `Papers.arxiv_2311_15746.HeisenbergKepler.integrated_satisfies_sys1_to_sys3`,
  `Papers.arxiv_2311_15746.HeisenbergKepler.integrated_sys4_poly_identity`,
  `Papers.arxiv_2311_15746.HeisenbergKepler.integrated_sys4_iff_coeffs_eq_zero`,
  `Papers.arxiv_2311_15746.HeisenbergKepler.sys4_literalTypo_counterexample`.
- **Trigonometric-quadratic angular/vertical family**:
  `Papers.arxiv_2311_15746.HeisenbergKepler.trigQuad`,
  `Papers.arxiv_2311_15746.HeisenbergKepler.contDiff_trigQuad`,
  `Papers.arxiv_2311_15746.HeisenbergKepler.partialDeriv_trigQuad_zero`,
  `Papers.arxiv_2311_15746.HeisenbergKepler.partialDeriv_trigQuad_one`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`, Appendix
`\label{AppendixIntegrals}`):
- `\eqref{EqForIntegral}`, `\eqref{Sys1}`–`\eqref{Sys6}`: `cylConfig`, `quadIntegralAnsatz`,
  `quadIntegralAnsatz_lieDeriv_eq_zero_iff_sys1_to_sys6`.
- Successive integration of `\eqref{Sys1}`–`\eqref{Sys4}`: `integratedA`, `integratedD`,
  `integratedB`, `integrated_satisfies_sys1_to_sys3`, `integrated_sys4_poly_identity`,
  `integrated_sys4_iff_coeffs_eq_zero`.

## Formalization Notes

In `heisenberg-motion.tex` (`arXiv:2311.15746`, Appendix
`\label{AppendixIntegrals}`):
- In the polynomial expansion of `\eqref{Sys4}`, the constant term is written
  `8(\alpha_{\theta\theta\theta} + \alpha_\theta)` rather than
  `8(\alpha_{\theta\theta\theta} + 4\alpha_\theta)`. The literal `+\alpha_\theta` fails for
  `\alpha(\theta, z) = \cos(2\theta)` (`sys4_literalTypo_counterexample`), whereas the repaired
  `+4\alpha_\theta` holds identically (`integrated_sys4_poly_identity`).
-/

@[expose] public section

namespace Papers.arxiv_2311_15746

namespace HeisenbergKepler

/-! ### Private Coordinate Calculus Helpers -/

section PrivateCalculusHelpers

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

private lemma contDiffAt_partialDeriv_of_succ {n m : ℕ} {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hf : ContDiffAt ℝ (m + 1) f x) (i : Fin n) :
    ContDiffAt ℝ m (Dynamics.partialDeriv i f) x := by
  have hfd : ContDiffAt ℝ m (fderiv ℝ f) x := by
    simpa [Nat.cast_add, Nat.cast_one] using hf.fderiv_right (m := m) (by norm_num)
  simpa only [Dynamics.partialDeriv_def] using hfd.clm_apply contDiffAt_const

private lemma differentiableAt_partialDeriv2 {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 3 f x) (i j : Fin n) :
    DifferentiableAt ℝ (Dynamics.partialDeriv i (Dynamics.partialDeriv j f)) x :=
  Dynamics.differentiableAt_partialDeriv (contDiffAt_partialDeriv_of_succ (m := 2) hf j) i

end PrivateCalculusHelpers

section TrigQuadHelpers

/-- Generic trigonometric-quadratic function in `(θ, z) : Fin 2 → ℝ`:
`(p_0 + p_1 z + p_2 z^2) cos(m θ) + (q_0 + q_1 z + q_2 z^2) sin(m θ) + r_0 + r_1 z + r_2 z^2`. -/
noncomputable def trigQuad (m p0 p1 p2 q0 q1 q2 r0 r1 r2 : ℝ) (tz : Fin 2 → ℝ) : ℝ :=
  (p0 + p1 * tz 1 + p2 * (tz 1) ^ 2) * Real.cos (m * tz 0) +
    (q0 + q1 * tz 1 + q2 * (tz 1) ^ 2) * Real.sin (m * tz 0) + r0 + r1 * tz 1 + r2 * (tz 1) ^ 2

lemma trigQuad_def (m p0 p1 p2 q0 q1 q2 r0 r1 r2 : ℝ) (tz : Fin 2 → ℝ) :
    trigQuad m p0 p1 p2 q0 q1 q2 r0 r1 r2 tz =
      (p0 + p1 * tz 1 + p2 * (tz 1) ^ 2) * Real.cos (m * tz 0) +
        (q0 + q1 * tz 1 + q2 * (tz 1) ^ 2) * Real.sin (m * tz 0) +
        r0 + r1 * tz 1 + r2 * (tz 1) ^ 2 := rfl

/-- Smoothness (`C^∞`) of `trigQuad`. -/
theorem contDiff_trigQuad (m p0 p1 p2 q0 q1 q2 r0 r1 r2 : ℝ) :
    ContDiff ℝ ⊤ (trigQuad m p0 p1 p2 q0 q1 q2 r0 r1 r2) := by
  have ht : ContDiff ℝ ⊤ (fun tz : Fin 2 → ℝ ↦ tz 0) := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0
  have hz : ContDiff ℝ ⊤ (fun tz : Fin 2 → ℝ ↦ tz 1) := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1
  have hp : ∀ a0 a1 a2 : ℝ, ContDiff ℝ ⊤ (fun tz : Fin 2 → ℝ ↦ a0 + a1 * tz 1 + a2 * (tz 1) ^ 2) :=
    fun a0 a1 a2 ↦ ((contDiff_const.add ((contDiff_const (c := a1)).mul hz)).add
      ((contDiff_const (c := a2)).mul (hz.pow 2)))
  exact ((((((hp p0 p1 p2).mul (Real.contDiff_cos.comp ((contDiff_const (c := m)).mul ht))).add
    ((hp q0 q1 q2).mul (Real.contDiff_sin.comp ((contDiff_const (c := m)).mul ht)))).add
    contDiff_const).add ((contDiff_const (c := r1)).mul hz)).add
    ((contDiff_const (c := r2)).mul (hz.pow 2)))

private lemma hasDerivAt_trigQuad_line (m p0 p1 p2 q0 q1 q2 r0 r1 r2 : ℝ) (tz e : Fin 2 → ℝ) :
    HasDerivAt (fun t : ℝ ↦ trigQuad m p0 p1 p2 q0 q1 q2 r0 r1 r2 (tz + t • e))
      (((p1 + 2 * p2 * tz 1) * e 1) * Real.cos (m * tz 0) +
          (p0 + p1 * tz 1 + p2 * (tz 1) ^ 2) * (-Real.sin (m * tz 0) * (m * e 0)) +
        (((q1 + 2 * q2 * tz 1) * e 1) * Real.sin (m * tz 0) +
          (q0 + q1 * tz 1 + q2 * (tz 1) ^ 2) * (Real.cos (m * tz 0) * (m * e 0))) +
        r1 * e 1 + 2 * r2 * tz 1 * e 1) 0 := by
  have ht := hasDerivAt_coord_add_smul tz e 0; have hz := hasDerivAt_coord_add_smul tz e 1
  have hp1 := ((hasDerivAt_const 0 p0).fun_add (hz.const_mul p1)).fun_add
    ((hz.fun_pow 2).const_mul p2)
  have hq1 := ((hasDerivAt_const 0 q0).fun_add (hz.const_mul q1)).fun_add
    ((hz.fun_pow 2).const_mul q2)
  exact (((((hp1.fun_mul (ht.const_mul m).cos).fun_add (hq1.fun_mul (ht.const_mul m).sin)).fun_add
    (hasDerivAt_const 0 r0)).fun_add (hz.const_mul r1)).fun_add
    ((hz.fun_pow 2).const_mul r2)).congr_deriv (by simp only [zero_smul, add_zero, zero_add]; ring)

/-- Partial derivative of `trigQuad` with respect to angle `θ` (`coordinate 0`). -/
theorem partialDeriv_trigQuad_zero (m p0 p1 p2 q0 q1 q2 r0 r1 r2 : ℝ) :
    Dynamics.partialDeriv 0 (trigQuad m p0 p1 p2 q0 q1 q2 r0 r1 r2) =
      trigQuad m (m * q0) (m * q1) (m * q2) (-m * p0) (-m * p1) (-m * p2) 0 0 0 := funext fun tz ↦
  partialDeriv_eq_of_hasDerivAt
    ((contDiff_trigQuad m p0 p1 p2 q0 q1 q2 r0 r1 r2).differentiable (by simp) tz)
    ((hasDerivAt_trigQuad_line m p0 p1 p2 q0 q1 q2 r0 r1 r2 tz (Pi.single 0 (1 : ℝ))).congr_deriv
      (by simp [trigQuad]; ring))

/-- Partial derivative of `trigQuad` with respect to vertical coordinate `z` (`coordinate 1`). -/
theorem partialDeriv_trigQuad_one (m p0 p1 p2 q0 q1 q2 r0 r1 r2 : ℝ) :
    Dynamics.partialDeriv 1 (trigQuad m p0 p1 p2 q0 q1 q2 r0 r1 r2) =
      trigQuad m p1 (2 * p2) 0 q1 (2 * q2) 0 r1 (2 * r2) 0 := funext fun tz ↦
  partialDeriv_eq_of_hasDerivAt
    ((contDiff_trigQuad m p0 p1 p2 q0 q1 q2 r0 r1 r2).differentiable (by simp) tz)
    ((hasDerivAt_trigQuad_line m p0 p1 p2 q0 q1 q2 r0 r1 r2 tz (Pi.single 1 (1 : ℝ))).congr_deriv
      (by simp [trigQuad]))

end TrigQuadHelpers

/-! ### 1. Quadratic Integral Ansatz and PDE System `(Sys1)`–`(Sys6)` -/

section QuadraticAnsatzAndPDESystem

/-- Configuration projection `(r, θ, z) : Fin 3 → ℝ` from cylindrical phase space
`Fin 5 → ℝ`. -/
def cylConfig (u : Fin 5 → ℝ) : Fin 3 → ℝ := ![u 0, u 1, u 2]

lemma cylConfig_def (u : Fin 5 → ℝ) : cylConfig u = ![u 0, u 1, u 2] := rfl

@[simp, grind =] lemma cylConfig_apply (u : Fin 5 → ℝ) :
    cylConfig u = ![u 0, u 1, u 2] := rfl

private lemma differentiableAt_cylConfig (u : Fin 5 → ℝ) : DifferentiableAt ℝ cylConfig u :=
  differentiableAt_pi.mpr fun i ↦ by
    fin_cases i <;> [exact differentiableAt_finCoord u 0; exact differentiableAt_finCoord u 1;
      exact differentiableAt_finCoord u 2]

private lemma partialDeriv_coord {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    Dynamics.partialDeriv i (fun y : Fin n → ℝ ↦ y j) x = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, Dynamics.partialDeriv_coord_self]
  · simp only [hij, ↓reduceIte, Dynamics.partialDeriv_coord_of_ne hij]

private lemma partialDeriv_comp_cylConfig {f : (Fin 3 → ℝ) → ℝ} {u : Fin 5 → ℝ}
    (hf : DifferentiableAt ℝ f (cylConfig u)) (i : Fin 5) :
    Dynamics.partialDeriv i (fun w ↦ f (cylConfig w)) u =
      if h : i.1 < 3 then Dynamics.partialDeriv ⟨i.1, h⟩ f (cylConfig u) else 0 := by
  have hcomp := Dynamics.partialDeriv_comp_vec (g := f) (φ := cylConfig) (x := u)
    hf (differentiableAt_cylConfig u) i
  change Dynamics.partialDeriv i (fun w ↦ f (cylConfig w)) u = _ at hcomp
  rw [hcomp, Fin.sum_univ_three]
  have h0 : (fun y : Fin 5 → ℝ ↦ cylConfig y 0) = fun y ↦ y 0 := rfl
  have h1 : (fun y : Fin 5 → ℝ ↦ cylConfig y 1) = fun y ↦ y 1 := rfl
  have h2 : (fun y : Fin 5 → ℝ ↦ cylConfig y 2) = fun y ↦ y 2 := rfl
  rw [h0, h1, h2, partialDeriv_coord, partialDeriv_coord, partialDeriv_coord]
  fin_cases i <;> simp

/-- Quadratic-in-momenta first integral ansatz
`F(r, θ, z, p_R, p_S) = a(r, θ, z) p_R^2 + d(r, θ, z) p_R p_S + b(r, θ, z) p_S^2 + h(r, θ, z)`. -/
def quadIntegralAnsatz (a d b h : (Fin 3 → ℝ) → ℝ) (u : Fin 5 → ℝ) : ℝ :=
  a (cylConfig u) * (u 3) ^ 2 + d (cylConfig u) * u 3 * u 4 +
    b (cylConfig u) * (u 4) ^ 2 + h (cylConfig u)

lemma quadIntegralAnsatz_def (a d b h : (Fin 3 → ℝ) → ℝ) (u : Fin 5 → ℝ) :
    quadIntegralAnsatz a d b h u =
      a (cylConfig u) * (u 3) ^ 2 + d (cylConfig u) * u 3 * u 4 +
        b (cylConfig u) * (u 4) ^ 2 + h (cylConfig u) := rfl

@[simp, grind =] lemma quadIntegralAnsatz_apply (a d b h : (Fin 3 → ℝ) → ℝ) (u : Fin 5 → ℝ) :
    quadIntegralAnsatz a d b h u =
      a (cylConfig u) * (u 3) ^ 2 + d (cylConfig u) * u 3 * u 4 +
        b (cylConfig u) * (u 4) ^ 2 + h (cylConfig u) := rfl

private lemma differentiableAt_quadIntegralAnsatz {a d b h : (Fin 3 → ℝ) → ℝ} {u : Fin 5 → ℝ}
    (ha : DifferentiableAt ℝ a (cylConfig u)) (hd : DifferentiableAt ℝ d (cylConfig u))
    (hb : DifferentiableAt ℝ b (cylConfig u)) (hh : DifferentiableAt ℝ h (cylConfig u)) :
    DifferentiableAt ℝ (quadIntegralAnsatz a d b h) u := by
  have hc := differentiableAt_cylConfig u
  have h3 := differentiableAt_finCoord u 3; have h4 := differentiableAt_finCoord u 4
  exact (((ha.comp u hc).fun_mul (h3.fun_pow 2)).fun_add
    (((hd.comp u hc).fun_mul h3).fun_mul h4)).fun_add
    ((hb.comp u hc).fun_mul (h4.fun_pow 2)) |>.fun_add (hh.comp u hc)

private lemma partialDeriv_quadIntegralAnsatz_all {a d b h : (Fin 3 → ℝ) → ℝ}
    {u : Fin 5 → ℝ} (ha : DifferentiableAt ℝ a (cylConfig u))
    (hd : DifferentiableAt ℝ d (cylConfig u)) (hb : DifferentiableAt ℝ b (cylConfig u))
    (hh : DifferentiableAt ℝ h (cylConfig u)) (i : Fin 5) :
    Dynamics.partialDeriv i (quadIntegralAnsatz a d b h) u =
      (if i = 0 then Dynamics.partialDeriv 0 a (cylConfig u) * (u 3) ^ 2 +
          Dynamics.partialDeriv 0 d (cylConfig u) * u 3 * u 4 +
          Dynamics.partialDeriv 0 b (cylConfig u) * (u 4) ^ 2 +
          Dynamics.partialDeriv 0 h (cylConfig u)
        else if i = 1 then Dynamics.partialDeriv 1 a (cylConfig u) * (u 3) ^ 2 +
          Dynamics.partialDeriv 1 d (cylConfig u) * u 3 * u 4 +
          Dynamics.partialDeriv 1 b (cylConfig u) * (u 4) ^ 2 +
          Dynamics.partialDeriv 1 h (cylConfig u)
        else if i = 2 then Dynamics.partialDeriv 2 a (cylConfig u) * (u 3) ^ 2 +
          Dynamics.partialDeriv 2 d (cylConfig u) * u 3 * u 4 +
          Dynamics.partialDeriv 2 b (cylConfig u) * (u 4) ^ 2 +
          Dynamics.partialDeriv 2 h (cylConfig u) else 0) +
        (if i = 3 then 2 * a (cylConfig u) * u 3 + d (cylConfig u) * u 4 else 0) +
        (if i = 4 then d (cylConfig u) * u 3 + 2 * b (cylConfig u) * u 4 else 0) := by
  have hc := differentiableAt_cylConfig u
  have ha0 : DifferentiableAt ℝ (fun w ↦ a (cylConfig w)) u := ha.comp u hc
  have hd0 : DifferentiableAt ℝ (fun w ↦ d (cylConfig w)) u := hd.comp u hc
  have hb0 : DifferentiableAt ℝ (fun w ↦ b (cylConfig w)) u := hb.comp u hc
  have hh0 : DifferentiableAt ℝ (fun w ↦ h (cylConfig w)) u := hh.comp u hc
  have h3 := differentiableAt_finCoord u 3; have h4 := differentiableAt_finCoord u 4
  have hfn : quadIntegralAnsatz a d b h = fun w ↦ a (cylConfig w) * (w 3 * w 3) +
      d (cylConfig w) * w 3 * w 4 + b (cylConfig w) * (w 4 * w 4) + h (cylConfig w) :=
    funext fun w ↦ by rw [quadIntegralAnsatz_def]; ring
  rw [hfn, Dynamics.partialDeriv_add i (((ha0.fun_mul (h3.fun_mul h3)).fun_add
      ((hd0.fun_mul h3).fun_mul h4)).fun_add (hb0.fun_mul (h4.fun_mul h4))) hh0,
    Dynamics.partialDeriv_add i ((ha0.fun_mul (h3.fun_mul h3)).fun_add
      ((hd0.fun_mul h3).fun_mul h4)) (hb0.fun_mul (h4.fun_mul h4)),
    Dynamics.partialDeriv_add i (ha0.fun_mul (h3.fun_mul h3)) ((hd0.fun_mul h3).fun_mul h4),
    Dynamics.partialDeriv_mul i ha0 (h3.fun_mul h3), Dynamics.partialDeriv_mul i h3 h3,
    Dynamics.partialDeriv_mul i (hd0.fun_mul h3) h4, Dynamics.partialDeriv_mul i hd0 h3,
    Dynamics.partialDeriv_mul i hb0 (h4.fun_mul h4), Dynamics.partialDeriv_mul i h4 h4,
    partialDeriv_comp_cylConfig ha i, partialDeriv_comp_cylConfig hd i,
    partialDeriv_comp_cylConfig hb i, partialDeriv_comp_cylConfig hh i,
    partialDeriv_coord i 3 u, partialDeriv_coord i 4 u]
  fin_cases i <;> simp <;> ring

/-- Explicit momentum-polynomial expansion of the Lie derivative of `quadIntegralAnsatz a d b h`
along `cylKeplerField k` at `![q 0, q 1, q 2, pR, pS]` when `q 0 ≠ 0`. -/
theorem lieDeriv_quadIntegralAnsatz_eq (k : ℝ) {a d b h : (Fin 3 → ℝ) → ℝ}
    {q : Fin 3 → ℝ} (hr : q 0 ≠ 0) (ha : DifferentiableAt ℝ a q) (hd : DifferentiableAt ℝ d q)
    (hb : DifferentiableAt ℝ b q) (hh : DifferentiableAt ℝ h q) (pR pS : ℝ) :
    let r := q 0; let z := q 2; let D := (r ^ 4 + 16 * z ^ 2) ^ ((3 : ℝ) / 2)
    fderiv ℝ (quadIntegralAnsatz a d b h) ![q 0, q 1, q 2, pR, pS]
      (cylKeplerField k ![q 0, q 1, q 2, pR, pS]) =
      Dynamics.partialDeriv 0 a q * pR ^ 3 + ((2 * Dynamics.partialDeriv 1 a q +
          r ^ 2 * (Dynamics.partialDeriv 2 a q + 2 * Dynamics.partialDeriv 0 d q)) /
          (2 * r ^ 2)) * (pR ^ 2 * pS) +
        ((4 * a q + r ^ 3 * Dynamics.partialDeriv 2 d q + 2 * r * (Dynamics.partialDeriv 1 d q +
          r ^ 2 * Dynamics.partialDeriv 0 b q)) / (2 * r ^ 3)) * (pR * pS ^ 2) +
        ((2 * d q + r ^ 3 * Dynamics.partialDeriv 2 b q + 2 * r * Dynamics.partialDeriv 1 b q) /
          (2 * r ^ 3)) * pS ^ 3 +
        ((2 * r ^ 3 * D * Dynamics.partialDeriv 0 h q - 8 * k * r ^ 6 * a q -
          16 * k * r ^ 5 * z * d q) / (2 * r ^ 3 * D)) * pR +
        ((r * D * (r ^ 2 * Dynamics.partialDeriv 2 h q + 2 * Dynamics.partialDeriv 1 h q) -
          4 * k * r ^ 6 * d q - 32 * k * r ^ 5 * z * b q) / (2 * r ^ 3 * D)) * pS := by
  intro r z D
  set u : Fin 5 → ℝ := ![q 0, q 1, q 2, pR, pS]
  have hcfg : cylConfig u = q := by ext i; fin_cases i <;> rfl
  have ha' : DifferentiableAt ℝ a (cylConfig u) := hcfg ▸ ha
  have hd' : DifferentiableAt ℝ d (cylConfig u) := hcfg ▸ hd
  have hb' : DifferentiableAt ℝ b (cylConfig u) := hcfg ▸ hb
  have hh' : DifferentiableAt ℝ h (cylConfig u) := hcfg ▸ hh
  rw [Dynamics.fderiv_apply_eq_dotProduct_grad, dotProduct, Fin.sum_univ_five]
  simp only [Dynamics.grad_apply]
  have hp0 := partialDeriv_quadIntegralAnsatz_all ha' hd' hb' hh' 0
  have hp1 := partialDeriv_quadIntegralAnsatz_all ha' hd' hb' hh' 1
  have hp2 := partialDeriv_quadIntegralAnsatz_all ha' hd' hb' hh' 2
  have hp3 := partialDeriv_quadIntegralAnsatz_all ha' hd' hb' hh' 3
  have hp4 := partialDeriv_quadIntegralAnsatz_all ha' hd' hb' hh' 4
  simp only [hcfg, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, zero_add] at hp0 hp1 hp2 hp3 hp4
  change Dynamics.partialDeriv 0 (quadIntegralAnsatz a d b h) u = _ at hp0
  change Dynamics.partialDeriv 1 (quadIntegralAnsatz a d b h) u = _ at hp1
  change Dynamics.partialDeriv 2 (quadIntegralAnsatz a d b h) u = _ at hp2
  change Dynamics.partialDeriv 3 (quadIntegralAnsatz a d b h) u = _ at hp3
  change Dynamics.partialDeriv 4 (quadIntegralAnsatz a d b h) u = _ at hp4
  rw [hp0, hp1, hp2, hp3, hp4, cylKeplerField_zero, cylKeplerField_one, cylKeplerField_two,
    cylKeplerField_three_eq_rpow, cylKeplerField_four_eq_rpow]
  have hu0 : u 0 = r := rfl; have hu2 : u 2 = z := rfl
  have hu3 : u 3 = pR := rfl; have hu4 : u 4 = pS := rfl
  rw [hu0, hu2, hu3, hu4]
  have hr' : r ≠ 0 := hr
  have hDne : D ≠ 0 := (Real.rpow_pos_of_pos (by positivity : 0 < r ^ 4 + 16 * z ^ 2) _).ne'
  have hDne2 : (r ^ 4 + z ^ 2 * 16) ^ ((3 : ℝ) / 2) ≠ 0 := by
    rw [mul_comm (z ^ 2) 16]; exact hDne
  dsimp only [D] at hDne ⊢
  field_simp [hr', hDne, hDne2]; ring

/-- Equivalence between vanishing of the Lie derivative of `quadIntegralAnsatz a d b h` along
`cylKeplerField k` for all momenta `(p_R, p_S)` and the six PDEs `\eqref{Sys1}`–`\eqref{Sys6}` at
a configuration point `q` with `q 0 ≠ 0`. -/
theorem quadIntegralAnsatz_lieDeriv_eq_zero_iff_sys1_to_sys6 (k : ℝ)
    {a d b h : (Fin 3 → ℝ) → ℝ} {q : Fin 3 → ℝ} (hr : q 0 ≠ 0)
    (ha : DifferentiableAt ℝ a q) (hd : DifferentiableAt ℝ d q)
    (hb : DifferentiableAt ℝ b q) (hh : DifferentiableAt ℝ h q) :
    (∀ pR pS : ℝ, fderiv ℝ (quadIntegralAnsatz a d b h) ![q 0, q 1, q 2, pR, pS]
        (cylKeplerField k ![q 0, q 1, q 2, pR, pS]) = 0) ↔
      Dynamics.partialDeriv 0 a q = 0 ∧ 2 * Dynamics.partialDeriv 1 a q +
          (q 0) ^ 2 * (Dynamics.partialDeriv 2 a q + 2 * Dynamics.partialDeriv 0 d q) = 0 ∧
        4 * a q + (q 0) ^ 3 * Dynamics.partialDeriv 2 d q +
          2 * q 0 * (Dynamics.partialDeriv 1 d q + (q 0) ^ 2 * Dynamics.partialDeriv 0 b q) = 0 ∧
        2 * d q + (q 0) ^ 3 * Dynamics.partialDeriv 2 b q +
          2 * q 0 * Dynamics.partialDeriv 1 b q = 0 ∧
        2 * (q 0) ^ 3 * (((q 0) ^ 4 + 16 * (q 2) ^ 2) ^ ((3 : ℝ) / 2)) *
            Dynamics.partialDeriv 0 h q -
          8 * k * (q 0) ^ 6 * a q - 16 * k * (q 0) ^ 5 * q 2 * d q = 0 ∧
        q 0 * (((q 0) ^ 4 + 16 * (q 2) ^ 2) ^ ((3 : ℝ) / 2)) *
            ((q 0) ^ 2 * Dynamics.partialDeriv 2 h q + 2 * Dynamics.partialDeriv 1 h q) -
          4 * k * (q 0) ^ 6 * d q - 32 * k * (q 0) ^ 5 * q 2 * b q = 0 := by
  set D := ((q 0) ^ 4 + 16 * (q 2) ^ 2) ^ ((3 : ℝ) / 2)
  have hDne : D ≠ 0 := (Real.rpow_pos_of_pos (by positivity : 0 < (q 0) ^ 4 + 16 * (q 2) ^ 2) _).ne'
  constructor
  · intro hzero
    have h10 := hzero 1 0; have h20 := hzero 2 0; have h01 := hzero 0 1
    have h02 := hzero 0 2; have h11 := hzero 1 1; have h1n1 := hzero 1 (-1)
    simp only [lieDeriv_quadIntegralAnsatz_eq k hr ha hd hb hh] at h10 h20 h01 h02 h11 h1n1
    have hc30 : Dynamics.partialDeriv 0 a q = 0 := by linarith
    have hc10 : (2 * (q 0) ^ 3 * D * Dynamics.partialDeriv 0 h q -
        8 * k * (q 0) ^ 6 * a q - 16 * k * (q 0) ^ 5 * q 2 * d q) / (2 * (q 0) ^ 3 * D) = 0 := by
      linarith
    have hc03 : (2 * d q + (q 0) ^ 3 * Dynamics.partialDeriv 2 b q +
        2 * q 0 * Dynamics.partialDeriv 1 b q) / (2 * (q 0) ^ 3) = 0 := by linarith
    have hc01 : (q 0 * D * ((q 0) ^ 2 * Dynamics.partialDeriv 2 h q +
          2 * Dynamics.partialDeriv 1 h q) - 4 * k * (q 0) ^ 6 * d q -
        32 * k * (q 0) ^ 5 * q 2 * b q) / (2 * (q 0) ^ 3 * D) = 0 := by linarith
    rw [hc30, hc10, hc03, hc01] at h11 h1n1
    exact ⟨hc30, (div_eq_zero_iff.mp (by linarith : (2 * Dynamics.partialDeriv 1 a q +
        (q 0) ^ 2 * (Dynamics.partialDeriv 2 a q + 2 * Dynamics.partialDeriv 0 d q)) /
        (2 * (q 0) ^ 2) = 0)).resolve_right (by positivity),
      (div_eq_zero_iff.mp (by linarith : (4 * a q + (q 0) ^ 3 * Dynamics.partialDeriv 2 d q +
        2 * q 0 * (Dynamics.partialDeriv 1 d q + (q 0) ^ 2 * Dynamics.partialDeriv 0 b q)) /
        (2 * (q 0) ^ 3) = 0)).resolve_right (mul_ne_zero two_ne_zero (pow_ne_zero 3 hr)),
      (div_eq_zero_iff.mp hc03).resolve_right (mul_ne_zero two_ne_zero (pow_ne_zero 3 hr)),
      (div_eq_zero_iff.mp hc10).resolve_right
        (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 hr)) hDne),
      (div_eq_zero_iff.mp hc01).resolve_right
        (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 hr)) hDne)⟩
  · rintro ⟨hs1, hs2, hs3, hs4, hs5, hs6⟩ pR pS
    rw [lieDeriv_quadIntegralAnsatz_eq k hr ha hd hb hh pR pS, hs1, hs2, hs3, hs4, hs5, hs6]; ring

end QuadraticAnsatzAndPDESystem

/-! ### 2. Successive Integration of `(Sys1)`–`(Sys3)` and Polynomial Reduction of `(Sys4)` -/

section SuccessiveIntegration

/-- Coefficient `a(r, θ, z) = α(θ, z)` solving `(Sys1)`. -/
def integratedA (α : (Fin 2 → ℝ) → ℝ) (q : Fin 3 → ℝ) : ℝ := α ![q 1, q 2]

lemma integratedA_def (α : (Fin 2 → ℝ) → ℝ) (q : Fin 3 → ℝ) :
    integratedA α q = α ![q 1, q 2] := rfl

/-- Coefficient `d(r, θ, z) = γ(θ, z) - (1/2) r α_z(θ, z) + α_θ(θ, z) / r` solving `(Sys2)`. -/
noncomputable def integratedD (α γ : (Fin 2 → ℝ) → ℝ) (q : Fin 3 → ℝ) : ℝ :=
  γ ![q 1, q 2] - (1 / 2) * q 0 * Dynamics.partialDeriv 1 α ![q 1, q 2] +
    Dynamics.partialDeriv 0 α ![q 1, q 2] / q 0

lemma integratedD_def (α γ : (Fin 2 → ℝ) → ℝ) (q : Fin 3 → ℝ) :
    integratedD α γ q =
      γ ![q 1, q 2] - (1 / 2) * q 0 * Dynamics.partialDeriv 1 α ![q 1, q 2] +
        Dynamics.partialDeriv 0 α ![q 1, q 2] / q 0 := rfl

/-- Coefficient `b(r, θ, z)` obtained by integrating `(Sys3)` in `r`. -/
noncomputable def integratedB (α γ ω : (Fin 2 → ℝ) → ℝ) (q : Fin 3 → ℝ) : ℝ :=
  α ![q 1, q 2] / (q 0) ^ 2 +
    Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 α) ![q 1, q 2] / (2 * (q 0) ^ 2) +
    (q 0) ^ 2 * Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 α) ![q 1, q 2] / 8 +
    Dynamics.partialDeriv 0 γ ![q 1, q 2] / q 0 -
    q 0 * Dynamics.partialDeriv 1 γ ![q 1, q 2] / 2 + ω ![q 1, q 2]

lemma integratedB_def (α γ ω : (Fin 2 → ℝ) → ℝ) (q : Fin 3 → ℝ) :
    integratedB α γ ω q =
      α ![q 1, q 2] / (q 0) ^ 2 +
        Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 α) ![q 1, q 2] / (2 * (q 0) ^ 2) +
        (q 0) ^ 2 * Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 α) ![q 1, q 2] / 8 +
        Dynamics.partialDeriv 0 γ ![q 1, q 2] / q 0 -
        q 0 * Dynamics.partialDeriv 1 γ ![q 1, q 2] / 2 + ω ![q 1, q 2] := rfl

private lemma differentiableAt_cylAngleZ (q : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ ![y 1, y 2]) q :=
  differentiableAt_pi.mpr fun i ↦ by
    fin_cases i <;> [exact differentiableAt_finCoord q 1; exact differentiableAt_finCoord q 2]

private lemma partialDeriv_comp_cylAngleZ {f : (Fin 2 → ℝ) → ℝ} {q : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f ![q 1, q 2]) (i : Fin 3) :
    Dynamics.partialDeriv i (fun y : Fin 3 → ℝ ↦ f ![y 1, y 2]) q =
      if i = 0 then 0 else if i = 1 then Dynamics.partialDeriv 0 f ![q 1, q 2]
      else Dynamics.partialDeriv 1 f ![q 1, q 2] := by
  have hcomp := Dynamics.partialDeriv_comp_vec (g := f)
    (φ := fun y : Fin 3 → ℝ ↦ ![y 1, y 2]) (x := q) hf (differentiableAt_cylAngleZ q) i
  change Dynamics.partialDeriv i (fun y : Fin 3 → ℝ ↦ f ![y 1, y 2]) q = _ at hcomp
  rw [hcomp, Fin.sum_univ_two]
  have h0 : (fun y : Fin 3 → ℝ ↦ (![y 1, y 2] : Fin 2 → ℝ) 0) = fun y ↦ y 1 := rfl
  have h1 : (fun y : Fin 3 → ℝ ↦ (![y 1, y 2] : Fin 2 → ℝ) 1) = fun y ↦ y 2 := rfl
  rw [h0, h1, partialDeriv_coord, partialDeriv_coord]
  fin_cases i <;> simp

private lemma hasDerivAt_angleZ_comp {f : (Fin 2 → ℝ) → ℝ} {q : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f ![q 1, q 2]) (i : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ f ![(q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) 1,
        (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) 2])
      (if i = 0 then 0 else if i = 1 then Dynamics.partialDeriv 0 f ![q 1, q 2]
      else Dynamics.partialDeriv 1 f ![q 1, q 2]) 0 := by
  let e : Fin 3 → ℝ := Pi.single i 1
  have hl : HasDerivAt (fun t : ℝ ↦ q + t • e) e 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) q).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const e)
  have hg : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ f ![y 1, y 2]) q :=
    hf.comp q (differentiableAt_cylAngleZ q)
  have hfd : HasFDerivAt (fun y : Fin 3 → ℝ ↦ f ![y 1, y 2])
      (fderiv ℝ (fun y : Fin 3 → ℝ ↦ f ![y 1, y 2]) q) (q + (0 : ℝ) • e) := by
    simpa using hg.hasFDerivAt
  have hc := hfd.comp_hasDerivAt 0 hl
  have hpd : fderiv ℝ (fun y : Fin 3 → ℝ ↦ f ![y 1, y 2]) q e =
      if i = 0 then 0 else if i = 1 then Dynamics.partialDeriv 0 f ![q 1, q 2]
      else Dynamics.partialDeriv 1 f ![q 1, q 2] := by
    rw [← Dynamics.partialDeriv_apply]; exact partialDeriv_comp_cylAngleZ hf i
  rwa [hpd] at hc

/-- Differentiability of `integratedA α` at `q`. -/
theorem differentiableAt_integratedA {α : (Fin 2 → ℝ) → ℝ} {q : Fin 3 → ℝ}
    (hα : DifferentiableAt ℝ α ![q 1, q 2]) : DifferentiableAt ℝ (integratedA α) q :=
  hα.comp q (differentiableAt_cylAngleZ q)

/-- Differentiability of `integratedD α γ` at `q` when `q 0 ≠ 0`. -/
theorem differentiableAt_integratedD {α γ : (Fin 2 → ℝ) → ℝ} {q : Fin 3 → ℝ} (hr : q 0 ≠ 0)
    (hα : ContDiffAt ℝ 2 α ![q 1, q 2]) (hγ : DifferentiableAt ℝ γ ![q 1, q 2]) :
    DifferentiableAt ℝ (integratedD α γ) q := by
  have h0 := differentiableAt_finCoord q 0
  have hz := differentiableAt_cylAngleZ q
  have h1 := hγ.comp q hz
  have h2 := ((differentiableAt_const (1 / 2 : ℝ)).fun_mul h0).fun_mul
    ((Dynamics.differentiableAt_partialDeriv hα 1).comp q hz)
  have h3 := differentiableAt_fun_div
    ((Dynamics.differentiableAt_partialDeriv hα 0).comp q hz) h0 hr
  exact (h1.fun_sub h2).fun_add h3

/-- Differentiability of `integratedB α γ ω` at `q` when `q 0 ≠ 0`. -/
theorem differentiableAt_integratedB {α γ ω : (Fin 2 → ℝ) → ℝ} {q : Fin 3 → ℝ} (hr : q 0 ≠ 0)
    (hα : ContDiffAt ℝ 3 α ![q 1, q 2]) (hγ : ContDiffAt ℝ 2 γ ![q 1, q 2])
    (hω : DifferentiableAt ℝ ω ![q 1, q 2]) :
    DifferentiableAt ℝ (integratedB α γ ω) q := by
  have h0 := differentiableAt_finCoord q 0; have hz := differentiableAt_cylAngleZ q
  have hr2 : (q 0) ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have ht1 := differentiableAt_fun_div ((hα.differentiableAt (by norm_num)).comp q hz)
    (h0.fun_pow 2) hr2
  have ht2 := differentiableAt_fun_div ((differentiableAt_partialDeriv2 hα 0 0).comp q hz)
    ((h0.fun_pow 2).const_mul 2) (mul_ne_zero two_ne_zero hr2)
  have ht3 := differentiableAt_fun_div ((h0.fun_pow 2).fun_mul
    ((differentiableAt_partialDeriv2 hα 1 1).comp q hz)) (differentiableAt_const (8 : ℝ))
    (by norm_num)
  have ht4 := differentiableAt_fun_div ((Dynamics.differentiableAt_partialDeriv hγ 0).comp q hz)
    h0 hr
  have ht5 := differentiableAt_fun_div (h0.fun_mul
    ((Dynamics.differentiableAt_partialDeriv hγ 1).comp q hz)) (differentiableAt_const (2 : ℝ))
    (by norm_num)
  exact ((((ht1.fun_add ht2).fun_add ht3).fun_add ht4).fun_sub ht5).fun_add (hω.comp q hz)

private lemma partialDeriv_integratedA {α : (Fin 2 → ℝ) → ℝ} {q : Fin 3 → ℝ}
    (hα : DifferentiableAt ℝ α ![q 1, q 2]) (i : Fin 3) :
    Dynamics.partialDeriv i (integratedA α) q = if i = 0 then 0
      else if i = 1 then Dynamics.partialDeriv 0 α ![q 1, q 2]
      else Dynamics.partialDeriv 1 α ![q 1, q 2] :=
  partialDeriv_comp_cylAngleZ hα i

private lemma partialDeriv_integratedD {α γ : (Fin 2 → ℝ) → ℝ} {q : Fin 3 → ℝ} (hr : q 0 ≠ 0)
    (hα : ContDiffAt ℝ 2 α ![q 1, q 2]) (hγ : DifferentiableAt ℝ γ ![q 1, q 2]) (i : Fin 3) :
    Dynamics.partialDeriv i (integratedD α γ) q =
      if i = 0 then -(1 / 2 : ℝ) * Dynamics.partialDeriv 1 α ![q 1, q 2] -
          Dynamics.partialDeriv 0 α ![q 1, q 2] / (q 0) ^ 2
      else if i = 1 then Dynamics.partialDeriv 0 γ ![q 1, q 2] -
          (1 / 2 : ℝ) * q 0 * Dynamics.partialDeriv 0 (Dynamics.partialDeriv 1 α) ![q 1, q 2] +
          Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 α) ![q 1, q 2] / q 0
      else Dynamics.partialDeriv 1 γ ![q 1, q 2] -
          (1 / 2 : ℝ) * q 0 * Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 α) ![q 1, q 2] +
          Dynamics.partialDeriv 1 (Dynamics.partialDeriv 0 α) ![q 1, q 2] / q 0 := by
  let e : Fin 3 → ℝ := Pi.single i 1
  have h0 := hasDerivAt_coord_add_smul q e 0
  have h1 := hasDerivAt_angleZ_comp hγ i
  have h2 := ((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).fun_mul h0).fun_mul
    (hasDerivAt_angleZ_comp (Dynamics.differentiableAt_partialDeriv hα 1) i)
  have h3 := (hasDerivAt_angleZ_comp (Dynamics.differentiableAt_partialDeriv hα 0) i).fun_div
    h0 (by simpa using hr)
  have hpd := partialDeriv_eq_of_hasDerivAt (differentiableAt_integratedD hr hα hγ)
    ((h1.fun_sub h2).fun_add h3)
  rw [hpd]; fin_cases i <;> (dsimp only [e]; simp; field_simp [hr])
  ring

private lemma partialDeriv_integratedB {α γ ω : (Fin 2 → ℝ) → ℝ} {q : Fin 3 → ℝ} (hr : q 0 ≠ 0)
    (hα : ContDiffAt ℝ 3 α ![q 1, q 2]) (hγ : ContDiffAt ℝ 2 γ ![q 1, q 2])
    (hω : DifferentiableAt ℝ ω ![q 1, q 2]) (i : Fin 3) :
    Dynamics.partialDeriv i (integratedB α γ ω) q =
      if i = 0 then -2 * α ![q 1, q 2] / (q 0) ^ 3 -
          Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 α) ![q 1, q 2] / (q 0) ^ 3 +
          q 0 * Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 α) ![q 1, q 2] / 4 -
          Dynamics.partialDeriv 0 γ ![q 1, q 2] / (q 0) ^ 2 -
          Dynamics.partialDeriv 1 γ ![q 1, q 2] / 2
      else if i = 1 then Dynamics.partialDeriv 0 α ![q 1, q 2] / (q 0) ^ 2 +
          Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 α))
            ![q 1, q 2] / (2 * (q 0) ^ 2) + (q 0) ^ 2 * Dynamics.partialDeriv 0
              (Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 α)) ![q 1, q 2] / 8 +
          Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 γ) ![q 1, q 2] / q 0 -
          q 0 * Dynamics.partialDeriv 0 (Dynamics.partialDeriv 1 γ) ![q 1, q 2] / 2 +
          Dynamics.partialDeriv 0 ω ![q 1, q 2]
      else Dynamics.partialDeriv 1 α ![q 1, q 2] / (q 0) ^ 2 +
          Dynamics.partialDeriv 1 (Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 α))
            ![q 1, q 2] / (2 * (q 0) ^ 2) + (q 0) ^ 2 * Dynamics.partialDeriv 1
              (Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 α)) ![q 1, q 2] / 8 +
          Dynamics.partialDeriv 1 (Dynamics.partialDeriv 0 γ) ![q 1, q 2] / q 0 -
          q 0 * Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 γ) ![q 1, q 2] / 2 +
          Dynamics.partialDeriv 1 ω ![q 1, q 2] := by
  let e : Fin 3 → ℝ := Pi.single i 1
  have h0 := hasDerivAt_coord_add_smul q e 0
  have hr2 : (q + (0 : ℝ) • e) 0 ^ 2 ≠ 0 := by simpa using pow_ne_zero 2 hr
  have ht1 := (hasDerivAt_angleZ_comp (hα.differentiableAt (by norm_num)) i).fun_div
    (h0.fun_pow 2) hr2
  have ht2 := (hasDerivAt_angleZ_comp (differentiableAt_partialDeriv2 hα 0 0) i).fun_div
    ((h0.fun_pow 2).const_mul 2) (mul_ne_zero two_ne_zero hr2)
  have ht3 := ((h0.fun_pow 2).fun_mul
    (hasDerivAt_angleZ_comp (differentiableAt_partialDeriv2 hα 1 1) i)).div_const (8 : ℝ)
  have ht4 := (hasDerivAt_angleZ_comp (Dynamics.differentiableAt_partialDeriv hγ 0) i).fun_div
    h0 (by simpa using hr)
  have ht5 := (h0.fun_mul
    (hasDerivAt_angleZ_comp (Dynamics.differentiableAt_partialDeriv hγ 1) i)).div_const (2 : ℝ)
  rw [partialDeriv_eq_of_hasDerivAt (differentiableAt_integratedB hr hα hγ hω)
    ((((ht1.fun_add ht2).fun_add ht3).fun_add ht4).fun_sub ht5 |>.fun_add
      (hasDerivAt_angleZ_comp hω i))]
  fin_cases i <;> (dsimp only [e]; simp; field_simp [hr])
  ring

/-- The triple `(integratedA α, integratedD α γ, integratedB α γ ω)` satisfies `(Sys1)`,
`(Sys2)`, and `(Sys3)` identically at every `q` with `q 0 ≠ 0` for `C³` `α`, `C²` `γ`,
and `C¹` `ω`. -/
theorem integrated_satisfies_sys1_to_sys3 {α γ ω : (Fin 2 → ℝ) → ℝ} {q : Fin 3 → ℝ}
    (hr : q 0 ≠ 0) (hα : ContDiffAt ℝ 3 α ![q 1, q 2]) (hγ : ContDiffAt ℝ 2 γ ![q 1, q 2])
    (hω : ContDiffAt ℝ 1 ω ![q 1, q 2]) :
    Dynamics.partialDeriv 0 (integratedA α) q = 0 ∧
      2 * Dynamics.partialDeriv 1 (integratedA α) q + (q 0) ^ 2 *
        (Dynamics.partialDeriv 2 (integratedA α) q +
          2 * Dynamics.partialDeriv 0 (integratedD α γ) q) = 0 ∧
      4 * integratedA α q + (q 0) ^ 3 * Dynamics.partialDeriv 2 (integratedD α γ) q +
        2 * q 0 * (Dynamics.partialDeriv 1 (integratedD α γ) q +
          (q 0) ^ 2 * Dynamics.partialDeriv 0 (integratedB α γ ω) q) = 0 := by
  have hα1 : DifferentiableAt ℝ α ![q 1, q 2] := hα.differentiableAt (by norm_num)
  have hα2 : ContDiffAt ℝ 2 α ![q 1, q 2] := hα.of_le (by norm_num)
  have hγ1 : DifferentiableAt ℝ γ ![q 1, q 2] := hγ.differentiableAt (by norm_num)
  have hω1 : DifferentiableAt ℝ ω ![q 1, q 2] := hω.differentiableAt one_ne_zero
  refine ⟨by rw [partialDeriv_integratedA hα1 0]; simp, ?_, ?_⟩
  · rw [partialDeriv_integratedA hα1 1, partialDeriv_integratedA hα1 2,
      partialDeriv_integratedD hr hα2 hγ1 0]
    simp; field_simp [hr]; ring
  · rw [integratedA_def, partialDeriv_integratedD hr hα2 hγ1 2,
      partialDeriv_integratedD hr hα2 hγ1 1, partialDeriv_integratedB hr hα hγ hω1 0]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [Dynamics.partialDeriv_comm hα2 0 1]; field_simp [hr]; ring

/-- Polynomial reduction identity for `(Sys4)`: for `C³` `α`, `C²` `γ`, `C¹` `ω`, and `q 0 ≠ 0`,
`8 * q 0 * (2 * integratedD α γ q + (q 0)^3 * ∂_z (integratedB α γ ω) q +
2 * q 0 * ∂_θ (integratedB α γ ω) q)` expands to a degree-6 polynomial in `r = q 0` whose
coefficients depend only on `![q 1, q 2]`, with constant term `8 * (∂_θθθ α + 4 * ∂_θ α)`. -/
theorem integrated_sys4_poly_identity {α γ ω : (Fin 2 → ℝ) → ℝ} {q : Fin 3 → ℝ}
    (hr : q 0 ≠ 0) (hα : ContDiffAt ℝ 3 α ![q 1, q 2]) (hγ : ContDiffAt ℝ 2 γ ![q 1, q 2])
    (hω : ContDiffAt ℝ 1 ω ![q 1, q 2]) :
    8 * q 0 * (2 * integratedD α γ q + (q 0) ^ 3 * Dynamics.partialDeriv 2 (integratedB α γ ω) q +
      2 * q 0 * Dynamics.partialDeriv 1 (integratedB α γ ω) q) =
      Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 α))
          ![q 1, q 2] * (q 0) ^ 6 -
        4 * Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 γ) ![q 1, q 2] * (q 0) ^ 5 +
        (2 * Dynamics.partialDeriv 0 (Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 α))
            ![q 1, q 2] + 8 * Dynamics.partialDeriv 1 ω ![q 1, q 2]) * (q 0) ^ 4 +
        4 * (Dynamics.partialDeriv 1 (Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 α))
            ![q 1, q 2] + 4 * Dynamics.partialDeriv 0 ω ![q 1, q 2]) * (q 0) ^ 2 +
        16 * (Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 γ) ![q 1, q 2] +
          γ ![q 1, q 2]) * q 0 +
        8 * (Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 α))
            ![q 1, q 2] + 4 * Dynamics.partialDeriv 0 α ![q 1, q 2]) := by
  have hω1 := hω.differentiableAt one_ne_zero
  rw [integratedD_def, partialDeriv_integratedB hr hα hγ hω1 2,
    partialDeriv_integratedB hr hα hγ hω1 1]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, one_ne_zero]
  rw [Dynamics.partialDeriv_comm hγ 0 1]; field_simp [hr]; ring

/-- Polynomial coefficient vanishing equivalence for `(Sys4)`: for `C³` `α`, `C²` `γ`, and
`C¹` `ω` at `tz = ![θ, z]`, `(integratedA α, integratedD α γ, integratedB α γ ω)` satisfies
`(Sys4)` for all `r > 0` iff all six coefficient PDEs vanish at `tz`. -/
theorem integrated_sys4_iff_coeffs_eq_zero {α γ ω : (Fin 2 → ℝ) → ℝ} {tz : Fin 2 → ℝ}
    (hα : ContDiffAt ℝ 3 α tz) (hγ : ContDiffAt ℝ 2 γ tz) (hω : ContDiffAt ℝ 1 ω tz) :
    (∀ r : ℝ, 0 < r → 2 * integratedD α γ ![r, tz 0, tz 1] +
        r ^ 3 * Dynamics.partialDeriv 2 (integratedB α γ ω) ![r, tz 0, tz 1] +
        2 * r * Dynamics.partialDeriv 1 (integratedB α γ ω) ![r, tz 0, tz 1] = 0) ↔
      Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 α)) tz = 0 ∧
        Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 γ) tz = 0 ∧
        2 * Dynamics.partialDeriv 0 (Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 α)) tz +
          8 * Dynamics.partialDeriv 1 ω tz = 0 ∧
        Dynamics.partialDeriv 1 (Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 α)) tz +
          4 * Dynamics.partialDeriv 0 ω tz = 0 ∧
        Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 γ) tz + γ tz = 0 ∧
        Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 α)) tz +
          4 * Dynamics.partialDeriv 0 α tz = 0 := by
  have htz : ∀ r : ℝ, (![(![r, tz 0, tz 1] : Fin 3 → ℝ) 1,
      (![r, tz 0, tz 1] : Fin 3 → ℝ) 2] : Fin 2 → ℝ) = tz := fun r ↦ by
    ext i; fin_cases i <;> rfl
  set A6 := Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 α)) tz
  set A5 := Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 γ) tz
  set A4 := 2 * Dynamics.partialDeriv 0 (Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 α)) tz +
    8 * Dynamics.partialDeriv 1 ω tz
  set A2 := Dynamics.partialDeriv 1 (Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 α)) tz +
    4 * Dynamics.partialDeriv 0 ω tz
  set A1 := Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 γ) tz + γ tz
  set A0 := Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 α)) tz +
    4 * Dynamics.partialDeriv 0 α tz
  have hid : ∀ r : ℝ, 0 < r → 8 * r * (2 * integratedD α γ ![r, tz 0, tz 1] +
        r ^ 3 * Dynamics.partialDeriv 2 (integratedB α γ ω) ![r, tz 0, tz 1] +
        2 * r * Dynamics.partialDeriv 1 (integratedB α γ ω) ![r, tz 0, tz 1]) =
      A6 * r ^ 6 - 4 * A5 * r ^ 5 + A4 * r ^ 4 + 4 * A2 * r ^ 2 + 16 * A1 * r + 8 * A0 :=
    fun r hr ↦ by
      simpa only [Matrix.cons_val_zero, htz r] using integrated_sys4_poly_identity
        (q := ![r, tz 0, tz 1]) hr.ne' (htz r ▸ hα) (htz r ▸ hγ) (htz r ▸ hω)
  constructor
  · intro hzero
    have hp : ∀ r : ℝ, 0 < r → A6 * r ^ 6 - 4 * A5 * r ^ 5 + A4 * r ^ 4 +
        4 * A2 * r ^ 2 + 16 * A1 * r + 8 * A0 = 0 := fun r hr ↦ by
      rw [← hid r hr, hzero r hr, mul_zero]
    have h1 := hp 1 (by norm_num); have h2 := hp 2 (by norm_num); have h3 := hp 3 (by norm_num)
    have h4 := hp 4 (by norm_num); have h5 := hp 5 (by norm_num); have h6 := hp 6 (by norm_num)
    norm_num at h1 h2 h3 h4 h5 h6
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hc6, hc5, hc4, hc2, hc1, hc0⟩ r hr
    exact (mul_eq_zero.mp (show 8 * r * _ = 0 by
      rw [hid r hr, hc6, hc5, hc4, hc2, hc1, hc0]; ring)).resolve_left
      (mul_ne_zero (by norm_num) hr.ne')

/-- Witness for the constant-term discrepancy in the polynomial expansion of `(Sys4)`:
for `α(θ, z) = cos(2θ)`, `γ = 0`, `ω = 0`, and `q = ![1, π/4, 0]`, the `(Sys4)` expression
vanishes identically, whereas the literal `8 (α_{θθθ} + α_θ)` formula evaluates to `-16 ≠ 0`. -/
theorem sys4_literalTypo_counterexample :
    let α : (Fin 2 → ℝ) → ℝ := fun tz ↦ Real.cos (2 * tz 0)
    let γ : (Fin 2 → ℝ) → ℝ := fun _ ↦ 0
    let ω : (Fin 2 → ℝ) → ℝ := fun _ ↦ 0
    let q : Fin 3 → ℝ := ![1, Real.pi / 4, 0]
    2 * integratedD α γ q + (q 0) ^ 3 * Dynamics.partialDeriv 2 (integratedB α γ ω) q +
        2 * q 0 * Dynamics.partialDeriv 1 (integratedB α γ ω) q = 0 ∧
      Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 α))
          ![q 1, q 2] * (q 0) ^ 6 -
        4 * Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 γ) ![q 1, q 2] * (q 0) ^ 5 +
        (2 * Dynamics.partialDeriv 0 (Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 α))
            ![q 1, q 2] + 8 * Dynamics.partialDeriv 1 ω ![q 1, q 2]) * (q 0) ^ 4 +
        4 * (Dynamics.partialDeriv 1 (Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 α))
            ![q 1, q 2] + 4 * Dynamics.partialDeriv 0 ω ![q 1, q 2]) * (q 0) ^ 2 +
        16 * (Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 γ) ![q 1, q 2] + γ ![q 1, q 2]) *
          q 0 +
        8 * (Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 α))
            ![q 1, q 2] + Dynamics.partialDeriv 0 α ![q 1, q 2]) ≠ 0 := by
  intro α γ ω q
  let α0 := trigQuad 2 1 0 0 0 0 0 0 0 0
  let γ0 := trigQuad 1 0 0 0 0 0 0 0 0 0
  let ω0 := trigQuad 2 0 0 0 0 0 0 0 0 0
  have hαeq : α = α0 := funext fun tz ↦ by simp [α, α0, trigQuad_def]
  have hγeq : γ = γ0 := funext fun tz ↦ by simp [γ, γ0, trigQuad_def]
  have hωeq : ω = ω0 := funext fun tz ↦ by simp [ω, ω0, trigQuad_def]
  have hq0 : q 0 ≠ 0 := by simp [q]
  have hpoly := integrated_sys4_poly_identity (α := α0) (γ := γ0) (ω := ω0) hq0
    (((contDiff_trigQuad 2 1 0 0 0 0 0 0 0 0).of_le (by simp)).contDiffAt)
    (((contDiff_trigQuad 1 0 0 0 0 0 0 0 0 0).of_le (by simp)).contDiffAt)
    (((contDiff_trigQuad 2 0 0 0 0 0 0 0 0 0).of_le (by simp)).contDiffAt)
  simp only [α0, γ0, ω0, partialDeriv_trigQuad_zero, partialDeriv_trigQuad_one, mul_zero,
    zero_mul, trigQuad_def, zero_add, add_zero] at hpoly
  rw [hαeq, hγeq, hωeq]
  refine ⟨(mul_eq_zero.mp (show 8 * q 0 * _ = 0 by rw [hpoly]; ring)).resolve_left
    (mul_ne_zero (by norm_num) hq0), ?_⟩
  simp only [α0, γ0, ω0, partialDeriv_trigQuad_zero, partialDeriv_trigQuad_one, mul_zero,
    zero_mul, trigQuad_def, zero_add, add_zero]
  rw [show 2 * (![q 1, q 2] : Fin 2 → ℝ) 0 = Real.pi / 2 by simp [q]; ring, Real.sin_pi_div_two]
  norm_num [q]

end SuccessiveIntegration

end HeisenbergKepler

end Papers.arxiv_2311_15746
