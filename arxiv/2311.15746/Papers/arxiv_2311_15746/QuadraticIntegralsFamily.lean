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
public import Papers.arxiv_2311_15746.QuadraticIntegralsPDE

/-!
# Explicit 14-Parameter Solution Family and `(Sys7)`–`(Sys8)` Reductions

Formalization of the 14-parameter family solving `(Sys1)`–`(Sys4)` and the reduction of
`(Sys5)`–`(Sys6)` to `(Sys7)`–`(Sys8)` from Appendix A of
`heisenberg-motion.tex`:
- the explicit 14-parameter solution family (`alphaParam`, `gammaParam`, `omegaParam`) and its
  representation in the `trigQuad` normal form (`alphaParam_eq_trigQuad`, `gammaParam_eq_trigQuad`,
  `omegaParam_eq_trigQuad`);
- `C^∞` smoothness (`contDiff_alphaParam`, `contDiff_gammaParam`, `contDiff_omegaParam`) and full
  verification of `(Sys4)` coefficient PDEs and `(Sys1)`–`(Sys4)` (`param_satisfies_sys4_coeffs`,
  `param_satisfies_sys1_to_sys4`);
- the reduced residuals `sys7Residual` and `sys8Residual` and exact factorizations
  (`sys5_param_eq_two_mul_r_cubed_mul_sys7`, `sys6_param_eq_r_mul_sys8`).

## Main declarations

- `HeisenbergKepler.alphaParam`, `HeisenbergKepler.gammaParam`, `HeisenbergKepler.omegaParam`,
  `HeisenbergKepler.alphaParam_eq_trigQuad`, `HeisenbergKepler.gammaParam_eq_trigQuad`,
  `HeisenbergKepler.omegaParam_eq_trigQuad`, `HeisenbergKepler.contDiff_alphaParam`,
  `HeisenbergKepler.contDiff_gammaParam`, `HeisenbergKepler.contDiff_omegaParam`,
  `HeisenbergKepler.param_satisfies_sys4_coeffs`, `HeisenbergKepler.param_satisfies_sys1_to_sys4`.
- `HeisenbergKepler.sys7Residual`, `HeisenbergKepler.sys8Residual`,
  `HeisenbergKepler.sys5_param_eq_two_mul_r_cubed_mul_sys7`,
  `HeisenbergKepler.sys6_param_eq_r_mul_sys8`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`, Appendix
`\label{AppendixIntegrals}`):
- Explicit 14-parameter solution to `\eqref{Sys4}`: `alphaParam`, `gammaParam`, `omegaParam`,
  `param_satisfies_sys4_coeffs`, `param_satisfies_sys1_to_sys4`.
- Reduction of `\eqref{Sys5}` and `\eqref{Sys6}` to `\eqref{Sys7}` and `\eqref{Sys8}`:
  `sys7Residual`, `sys8Residual`, `sys5_param_eq_two_mul_r_cubed_mul_sys7`,
  `sys6_param_eq_r_mul_sys8`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_15746

namespace HeisenbergKepler

/-! ### Explicit 14-Parameter Family and `(Sys7)`–`(Sys8)` Reductions -/

section ExplicitParameterFamily

/-- Explicit 9-parameter solution `α(θ, z)` to the angular/vertical PDE system `(Sys4)`
(with `c 0 .. c 8` indexing `c₁ .. c₉`). -/
noncomputable def alphaParam (c : Fin 9 → ℝ) (tz : Fin 2 → ℝ) : ℝ :=
  (c 6 + c 0 * tz 1 + c 3 * (tz 1) ^ 2) -
    ((c 7 + c 1 * tz 1 + c 4 * (tz 1) ^ 2) / 2) * Real.cos (2 * tz 0) +
    ((c 8 + c 2 * tz 1 + c 5 * (tz 1) ^ 2) / 2) * Real.sin (2 * tz 0)

lemma alphaParam_def (c : Fin 9 → ℝ) (tz : Fin 2 → ℝ) :
    alphaParam c tz =
      (c 6 + c 0 * tz 1 + c 3 * (tz 1) ^ 2) -
        ((c 7 + c 1 * tz 1 + c 4 * (tz 1) ^ 2) / 2) * Real.cos (2 * tz 0) +
        ((c 8 + c 2 * tz 1 + c 5 * (tz 1) ^ 2) / 2) * Real.sin (2 * tz 0) := rfl

/-- Explicit 4-parameter solution `γ(θ, z)` to `(Sys4)` (with `s 1 .. s 4` indexing
`s₂ .. s₅`). -/
noncomputable def gammaParam (s : Fin 5 → ℝ) (tz : Fin 2 → ℝ) : ℝ :=
  (s 1 + s 3 * tz 1) * Real.cos (tz 0) + (s 2 + s 4 * tz 1) * Real.sin (tz 0)

lemma gammaParam_def (s : Fin 5 → ℝ) (tz : Fin 2 → ℝ) :
    gammaParam s tz =
      (s 1 + s 3 * tz 1) * Real.cos (tz 0) + (s 2 + s 4 * tz 1) * Real.sin (tz 0) := rfl

/-- Explicit solution `ω(θ, z)` paired with `alphaParam c` in `(Sys4)` (with `s 0` indexing
`s₁`). -/
noncomputable def omegaParam (c : Fin 9 → ℝ) (s : Fin 5 → ℝ) (tz : Fin 2 → ℝ) : ℝ :=
  s 0 - ((c 1 + 2 * c 4 * tz 1) / 4) * Real.sin (2 * tz 0) -
    ((c 2 + 2 * c 5 * tz 1) / 4) * Real.cos (2 * tz 0)

lemma omegaParam_def (c : Fin 9 → ℝ) (s : Fin 5 → ℝ) (tz : Fin 2 → ℝ) :
    omegaParam c s tz =
      s 0 - ((c 1 + 2 * c 4 * tz 1) / 4) * Real.sin (2 * tz 0) -
        ((c 2 + 2 * c 5 * tz 1) / 4) * Real.cos (2 * tz 0) := rfl

/-- Expresses `alphaParam c` in the canonical `trigQuad` normal form. -/
lemma alphaParam_eq_trigQuad (c : Fin 9 → ℝ) :
    alphaParam c = trigQuad 2 (-(c 7 / 2)) (-(c 1 / 2)) (-(c 4 / 2))
      (c 8 / 2) (c 2 / 2) (c 5 / 2) (c 6) (c 0) (c 3) := funext fun tz ↦ by
  simp only [alphaParam_def, trigQuad_def]; ring

/-- Expresses `gammaParam s` in the canonical `trigQuad` normal form. -/
lemma gammaParam_eq_trigQuad (s : Fin 5 → ℝ) :
    gammaParam s = trigQuad 1 (s 1) (s 3) 0 (s 2) (s 4) 0 0 0 0 := funext fun tz ↦ by
  simp only [gammaParam_def, trigQuad_def, one_mul]; ring

/-- Expresses `omegaParam c s` in the canonical `trigQuad` normal form. -/
lemma omegaParam_eq_trigQuad (c : Fin 9 → ℝ) (s : Fin 5 → ℝ) :
    omegaParam c s = trigQuad 2 (-(c 2 / 4)) (-(c 5 / 2)) 0 (-(c 1 / 4))
      (-(c 4 / 2)) 0 (s 0) 0 0 := funext fun tz ↦ by
  simp only [omegaParam_def, trigQuad_def]; ring

/-- Smoothness of `alphaParam c`. -/
theorem contDiff_alphaParam (c : Fin 9 → ℝ) : ContDiff ℝ ⊤ (alphaParam c) :=
  alphaParam_eq_trigQuad c ▸ contDiff_trigQuad ..

/-- Smoothness of `gammaParam s`. -/
theorem contDiff_gammaParam (s : Fin 5 → ℝ) : ContDiff ℝ ⊤ (gammaParam s) :=
  gammaParam_eq_trigQuad s ▸ contDiff_trigQuad ..

/-- Smoothness of `omegaParam c s`. -/
theorem contDiff_omegaParam (c : Fin 9 → ℝ) (s : Fin 5 → ℝ) : ContDiff ℝ ⊤ (omegaParam c s) :=
  omegaParam_eq_trigQuad c s ▸ contDiff_trigQuad ..

/-- The explicit 14-parameter family `(alphaParam c, gammaParam s, omegaParam c s)` satisfies all
six coefficient PDEs of `(Sys4)` everywhere. -/
theorem param_satisfies_sys4_coeffs (c : Fin 9 → ℝ) (s : Fin 5 → ℝ) (tz : Fin 2 → ℝ) :
    Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1
        (alphaParam c))) tz = 0 ∧
      Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1 (gammaParam s)) tz = 0 ∧
      2 * Dynamics.partialDeriv 0 (Dynamics.partialDeriv 1 (Dynamics.partialDeriv 1
          (alphaParam c))) tz + 8 * Dynamics.partialDeriv 1 (omegaParam c s) tz = 0 ∧
      Dynamics.partialDeriv 1 (Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0
          (alphaParam c))) tz + 4 * Dynamics.partialDeriv 0 (omegaParam c s) tz = 0 ∧
      Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 (gammaParam s)) tz + gammaParam s tz = 0 ∧
      Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0 (Dynamics.partialDeriv 0
          (alphaParam c))) tz + 4 * Dynamics.partialDeriv 0 (alphaParam c) tz = 0 := by
  rw [alphaParam_eq_trigQuad, gammaParam_eq_trigQuad, omegaParam_eq_trigQuad]
  simp only [partialDeriv_trigQuad_zero, partialDeriv_trigQuad_one, trigQuad_def]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- The integrated family `(integratedA (alphaParam c), integratedD (alphaParam c) (gammaParam s),
integratedB (alphaParam c) (gammaParam s) (omegaParam c s))` satisfies `(Sys1)`–`(Sys4)` at
every `q` with `q 0 ≠ 0`. -/
theorem param_satisfies_sys1_to_sys4 (c : Fin 9 → ℝ) (s : Fin 5 → ℝ) {q : Fin 3 → ℝ}
    (hr : q 0 ≠ 0) :
    Dynamics.partialDeriv 0 (integratedA (alphaParam c)) q = 0 ∧
      2 * Dynamics.partialDeriv 1 (integratedA (alphaParam c)) q +
        (q 0) ^ 2 * (Dynamics.partialDeriv 2 (integratedA (alphaParam c)) q +
          2 * Dynamics.partialDeriv 0 (integratedD (alphaParam c) (gammaParam s)) q) = 0 ∧
      4 * integratedA (alphaParam c) q +
        (q 0) ^ 3 * Dynamics.partialDeriv 2 (integratedD (alphaParam c) (gammaParam s)) q +
        2 * q 0 * (Dynamics.partialDeriv 1 (integratedD (alphaParam c) (gammaParam s)) q +
          (q 0) ^ 2 * Dynamics.partialDeriv 0
            (integratedB (alphaParam c) (gammaParam s) (omegaParam c s)) q) = 0 ∧
      2 * integratedD (alphaParam c) (gammaParam s) q + (q 0) ^ 3 * Dynamics.partialDeriv 2
          (integratedB (alphaParam c) (gammaParam s) (omegaParam c s)) q +
        2 * q 0 * Dynamics.partialDeriv 1
          (integratedB (alphaParam c) (gammaParam s) (omegaParam c s)) q = 0 := by
  have hα3 : ContDiffAt ℝ 3 (alphaParam c) ![q 1, q 2] :=
    ((contDiff_alphaParam c).of_le (by simp)).contDiffAt
  have hγ2 : ContDiffAt ℝ 2 (gammaParam s) ![q 1, q 2] :=
    ((contDiff_gammaParam s).of_le (by simp)).contDiffAt
  have hω1 : ContDiffAt ℝ 1 (omegaParam c s) ![q 1, q 2] :=
    ((contDiff_omegaParam c s).of_le (by simp)).contDiffAt
  obtain ⟨h1, h2, h3⟩ := integrated_satisfies_sys1_to_sys3 hr hα3 hγ2 hω1
  have hpoly := integrated_sys4_poly_identity hr hα3 hγ2 hω1
  obtain ⟨c6, c5, c4, c2, c1, c0⟩ := param_satisfies_sys4_coeffs c s ![q 1, q 2]
  rw [c6, c5, c4, c2, c1, c0] at hpoly
  exact ⟨h1, h2, h3, (mul_eq_zero.mp (show 8 * q 0 * _ = 0 by rw [hpoly]; ring)).resolve_left
    (mul_ne_zero (by norm_num) hr)⟩

/-- Left-hand side of `\eqref{Sys7}` after substituting the 14-parameter solution and dividing
`\eqref{Sys5}` by `2 r^3`. -/
noncomputable def sys7Residual (k : ℝ) (c : Fin 9 → ℝ) (s : Fin 5 → ℝ)
    (h : (Fin 3 → ℝ) → ℝ) (q : Fin 3 → ℝ) : ℝ :=
  ((q 0) ^ 4 + 16 * (q 2) ^ 2) ^ ((3 : ℝ) / 2) * Dynamics.partialDeriv 0 h q +
    2 * k * q 0 * (c 7 * (q 0) ^ 2 - q 2 * (4 * c 8 + q 2 * (4 * c 2 + c 4 * (q 0) ^ 2 +
      4 * c 5 * q 2))) * Real.cos (2 * q 1) -
    2 * k * q 0 * (c 8 * (q 0) ^ 2 + q 2 * (4 * c 7 + q 2 * (4 * c 1 - c 5 * (q 0) ^ 2 +
      4 * c 4 * q 2))) * Real.sin (2 * q 1) - 4 * k * (q 0) ^ 3 * (c 6 - c 3 * (q 2) ^ 2) -
    8 * k * (q 0) ^ 2 * q 2 *
      ((s 1 + s 3 * q 2) * Real.cos (q 1) + (s 2 + s 4 * q 2) * Real.sin (q 1))

lemma sys7Residual_def (k : ℝ) (c : Fin 9 → ℝ) (s : Fin 5 → ℝ) (h : (Fin 3 → ℝ) → ℝ)
    (q : Fin 3 → ℝ) : sys7Residual k c s h q =
      ((q 0) ^ 4 + 16 * (q 2) ^ 2) ^ ((3 : ℝ) / 2) * Dynamics.partialDeriv 0 h q +
        2 * k * q 0 * (c 7 * (q 0) ^ 2 - q 2 * (4 * c 8 + q 2 * (4 * c 2 + c 4 * (q 0) ^ 2 +
          4 * c 5 * q 2))) * Real.cos (2 * q 1) -
        2 * k * q 0 * (c 8 * (q 0) ^ 2 + q 2 * (4 * c 7 + q 2 * (4 * c 1 - c 5 * (q 0) ^ 2 +
          4 * c 4 * q 2))) * Real.sin (2 * q 1) - 4 * k * (q 0) ^ 3 * (c 6 - c 3 * (q 2) ^ 2) -
        8 * k * (q 0) ^ 2 * q 2 *
          ((s 1 + s 3 * q 2) * Real.cos (q 1) + (s 2 + s 4 * q 2) * Real.sin (q 1)) := rfl

/-- Left-hand side of `\eqref{Sys8}` after substituting the 14-parameter solution and dividing
`\eqref{Sys6}` by `r`. -/
noncomputable def sys8Residual (k : ℝ) (c : Fin 9 → ℝ) (s : Fin 5 → ℝ)
    (h : (Fin 3 → ℝ) → ℝ) (q : Fin 3 → ℝ) : ℝ :=
  ((q 0) ^ 4 + 16 * (q 2) ^ 2) ^ ((3 : ℝ) / 2) *
      ((q 0) ^ 2 * Dynamics.partialDeriv 2 h q + 2 * Dynamics.partialDeriv 1 h q) +
    2 * c 0 * k * (q 0) ^ 2 * ((q 0) ^ 4 - 16 * (q 2) ^ 2) -
    k * (q 0) ^ 2 * (4 * c 8 * (q 0) ^ 2 + c 1 * ((q 0) ^ 4 + 16 * (q 2) ^ 2) - 2 * q 2 *
      (-8 * c 7 + 2 * c 2 * (q 0) ^ 2 + c 4 * (q 0) ^ 4 + 6 * c 5 * (q 0) ^ 2 * q 2 -
        8 * c 4 * (q 2) ^ 2)) * Real.cos (2 * q 1) +
    k * (q 0) ^ 2 * (-4 * c 7 * (q 0) ^ 2 + c 2 * ((q 0) ^ 4 + 16 * (q 2) ^ 2) + 2 * q 2 *
      (8 * c 8 + 2 * c 1 * (q 0) ^ 2 - c 5 * (q 0) ^ 4 + 6 * c 4 * (q 0) ^ 2 * q 2 +
        8 * c 5 * (q 2) ^ 2)) * Real.sin (2 * q 1) -
    4 * k * (q 0) ^ 3 * (s 1 * (q 0) ^ 2 + q 2 * (8 * s 2 - 3 * s 3 * (q 0) ^ 2 + 8 * s 4 * q 2)) *
      Real.cos (q 1) +
    4 * k * (q 0) ^ 3 * (-s 2 * (q 0) ^ 2 + q 2 * (8 * s 1 + 3 * s 4 * (q 0) ^ 2 + 8 * s 3 * q 2)) *
      Real.sin (q 1) -
    4 * k * (q 0) ^ 2 * q 2 * (8 * c 6 + 8 * s 0 * (q 0) ^ 2 + c 3 * ((q 0) ^ 4 + 8 * (q 2) ^ 2))

lemma sys8Residual_def (k : ℝ) (c : Fin 9 → ℝ) (s : Fin 5 → ℝ) (h : (Fin 3 → ℝ) → ℝ)
    (q : Fin 3 → ℝ) : sys8Residual k c s h q =
      ((q 0) ^ 4 + 16 * (q 2) ^ 2) ^ ((3 : ℝ) / 2) *
          ((q 0) ^ 2 * Dynamics.partialDeriv 2 h q + 2 * Dynamics.partialDeriv 1 h q) +
        2 * c 0 * k * (q 0) ^ 2 * ((q 0) ^ 4 - 16 * (q 2) ^ 2) -
        k * (q 0) ^ 2 * (4 * c 8 * (q 0) ^ 2 + c 1 * ((q 0) ^ 4 + 16 * (q 2) ^ 2) - 2 * q 2 *
          (-8 * c 7 + 2 * c 2 * (q 0) ^ 2 + c 4 * (q 0) ^ 4 + 6 * c 5 * (q 0) ^ 2 * q 2 -
            8 * c 4 * (q 2) ^ 2)) * Real.cos (2 * q 1) +
        k * (q 0) ^ 2 * (-4 * c 7 * (q 0) ^ 2 + c 2 * ((q 0) ^ 4 + 16 * (q 2) ^ 2) + 2 * q 2 *
          (8 * c 8 + 2 * c 1 * (q 0) ^ 2 - c 5 * (q 0) ^ 4 + 6 * c 4 * (q 0) ^ 2 * q 2 +
            8 * c 5 * (q 2) ^ 2)) * Real.sin (2 * q 1) -
        4 * k * (q 0) ^ 3 * (s 1 * (q 0) ^ 2 +
          q 2 * (8 * s 2 - 3 * s 3 * (q 0) ^ 2 + 8 * s 4 * q 2)) * Real.cos (q 1) +
        4 * k * (q 0) ^ 3 * (-s 2 * (q 0) ^ 2 +
          q 2 * (8 * s 1 + 3 * s 4 * (q 0) ^ 2 + 8 * s 3 * q 2)) * Real.sin (q 1) -
        4 * k * (q 0) ^ 2 * q 2 *
          (8 * c 6 + 8 * s 0 * (q 0) ^ 2 + c 3 * ((q 0) ^ 4 + 8 * (q 2) ^ 2)) := rfl

/-- Exact reduction of `(Sys5)` to `2 * r^3 * sys7Residual` upon substituting the 14-parameter
solution `(alphaParam c, gammaParam s, omegaParam c s)`. -/
theorem sys5_param_eq_two_mul_r_cubed_mul_sys7 (k : ℝ) (c : Fin 9 → ℝ) (s : Fin 5 → ℝ)
    (h : (Fin 3 → ℝ) → ℝ) {q : Fin 3 → ℝ} (hr : q 0 ≠ 0) :
    2 * (q 0) ^ 3 * (((q 0) ^ 4 + 16 * (q 2) ^ 2) ^ ((3 : ℝ) / 2)) * Dynamics.partialDeriv 0 h q -
        8 * k * (q 0) ^ 6 * integratedA (alphaParam c) q -
        16 * k * (q 0) ^ 5 * q 2 * integratedD (alphaParam c) (gammaParam s) q =
      2 * (q 0) ^ 3 * sys7Residual k c s h q := by
  rw [integratedA_def, integratedD_def, sys7Residual_def, alphaParam_eq_trigQuad,
    gammaParam_eq_trigQuad]
  simp only [partialDeriv_trigQuad_zero, partialDeriv_trigQuad_one, trigQuad_def,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hr]; ring

/-- Exact reduction of `(Sys6)` to `r * sys8Residual` upon substituting the 14-parameter
solution `(alphaParam c, gammaParam s, omegaParam c s)`. -/
theorem sys6_param_eq_r_mul_sys8 (k : ℝ) (c : Fin 9 → ℝ) (s : Fin 5 → ℝ)
    (h : (Fin 3 → ℝ) → ℝ) {q : Fin 3 → ℝ} (hr : q 0 ≠ 0) :
    q 0 * (((q 0) ^ 4 + 16 * (q 2) ^ 2) ^ ((3 : ℝ) / 2)) *
          ((q 0) ^ 2 * Dynamics.partialDeriv 2 h q + 2 * Dynamics.partialDeriv 1 h q) -
        4 * k * (q 0) ^ 6 * integratedD (alphaParam c) (gammaParam s) q -
        32 * k * (q 0) ^ 5 * q 2 * integratedB (alphaParam c) (gammaParam s) (omegaParam c s) q =
      q 0 * sys8Residual k c s h q := by
  rw [integratedD_def, integratedB_def, sys8Residual_def, alphaParam_eq_trigQuad,
    gammaParam_eq_trigQuad, omegaParam_eq_trigQuad]
  simp only [partialDeriv_trigQuad_zero, partialDeriv_trigQuad_one, trigQuad_def,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hr]; ring

end ExplicitParameterFamily

end HeisenbergKepler

end Papers.arxiv_2311_15746
