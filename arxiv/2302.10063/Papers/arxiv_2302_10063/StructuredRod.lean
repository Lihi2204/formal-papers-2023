/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryn Davies, Lorenzo Morini, "Super band
   gaps and periodic approximants of generalised Fibonacci tilings", arXiv:2302.10063 (v1),
   https://arxiv.org/abs/2302.10063. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2302_10063.TilingsAndTraces

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Super Band Gaps and Canonical Periodicity in Structured Rods

Formalization of `\label{sec:rods}` (`L659–726`) of Bryn Davies and Lorenzo Morini,
*Super band gaps and periodic approximants of generalised Fibonacci tilings*
(`arXiv:2302.10063v1`, `main.tex`), under standard Lean axioms:

1. **Axial wave equation and general solution (`\eqref{axialwave}`, `L661–670`)**: defines the
   reciprocal squared wave speed `rodWaveCoeff` (`Q_X = ρ_X / E_X`) and general harmonic
   displacement `rodDisp`, proving first and second derivative identities `hasDerivAt_rodDisp` and
   `hasDerivAt_rodDisp_deriv` solving `u'' + Q ω² u = 0` for `0 ≤ Q`.
2. **Transfer matrix and ODE boundary-value derivation (`\eqref{Tmrod}`, `L672–689`)**: constructs
   `rodElement` in `SL(2, ℝ)` with its continuous `ω → 0` extension `Matrix.of ![![1, l / (E * A)],
   ![0, 1]]` (`rodElement_zero`, `rodElement_apply_ne_zero`, `rodElement_tendsto_zero`), proves
   that every solution pair `(u, u')` of the boundary-value ODE on `[0, l]` propagates by
   `rodElement` (`rod_ode_boundary_transfer`) via two-sided Grönwall uniqueness, and defines
   `rodTransfer`, `rodTraceSeq`, and `rodCellLength`, linking to Floquet–Bloch dispersion and super
   band gaps from `TilingsAndTraces`.
3. **Canonical configuration and spectral periodicity (`L720–725`)**: when `E_A = E_B = E`,
   `ρ_A = ρ_B = ρ`, and `l_A = l_B = l`, proves symmetry (`rodTraceSeq_canonical_even`),
   half-period antiperiodicity (`rodTraceSeq_canonical_antiperiodic`), and full periodicity
   (`rodTraceSeq_canonical_periodic`) for all generalised Fibonacci parameters `m_fib, l_fib, n`,
   along with the explicit golden-mean traces `rodTraceSeq_canonical_zero`,
   `rodTraceSeq_canonical_one`, and `rodTraceSeq_canonical_two`, and the sign-discrepancy witness
   `erratum_rod_canonical_x2_sign`.

## Main declarations

* `Papers.arxiv_2302_10063.StructuredRod.rodWaveCoeff`, `rodWaveCoeff_def`, `rodDisp`,
  `rodDisp_def`, `rodDisp_zero`, `hasDerivAt_rodDisp`, `hasDerivAt_rodDisp_deriv`.
* `Papers.arxiv_2302_10063.StructuredRod.rodElement`, `rodElement_def`, `rodElement_zero`,
  `rodElement_apply_ne_zero`, `rodElement_neg`, `rodElement_trace`, `rodElement_tendsto_zero`,
  `rod_ode_boundary_transfer`.
* `Papers.arxiv_2302_10063.StructuredRod.rodTransfer`, `rodTransfer_def`, `rodTransfer_zero`,
  `rodTransfer_one`, `rodTransfer_add_two`, `rodTransfer_neg`, `rodTraceSeq`, `rodTraceSeq_def`,
  `rodTraceSeq_eq_trace_rodTransfer`, `rodTraceSeq_zero`, `rodTraceSeq_one`, `rodTraceSeq_neg`,
  `rodCellLength`, `rodCellLength_def`, `rodCellLength_pos`, `rod_propagateWord_genFibWord`,
  `rod_blochMode_dispersion_iff`, `rod_bandGap_iff_no_real_blochMode`,
  `rod_superBandGap_no_real_blochMode`.
* `Papers.arxiv_2302_10063.StructuredRod.canonicalConjugatedRod`, `canonicalConjugatedRod_def`,
  `rodTraceSeq_canonical_even`, `rodTraceSeq_canonical_antiperiodic`,
  `rodTraceSeq_canonical_periodic`, `rodTraceSeq_canonical_zero`, `rodTraceSeq_canonical_one`,
  `rodTraceSeq_canonical_two`, `erratum_rod_canonical_x2_sign`.

## Source correspondence

Corresponds to `main.tex`, Subsection `\label{sec:rods}`
(`L659–726`):
* `\eqref{axialwave}` (`L661–670`): `rodWaveCoeff`, `rodDisp`, `hasDerivAt_rodDisp`,
  `hasDerivAt_rodDisp_deriv`.
* `\eqref{Tmrod}` (`L672–689`): `rodElement`, `rodElement_zero`, `rodElement_apply_ne_zero`,
  `rodElement_trace`, `rodElement_tendsto_zero`, `rod_ode_boundary_transfer`, `rodTransfer`,
  `rodTraceSeq`, `rodCellLength`, `rod_propagateWord_genFibWord`, `rod_blochMode_dispersion_iff`,
  `rod_bandGap_iff_no_real_blochMode`, `rod_superBandGap_no_real_blochMode`.
* Canonical configuration (`L720–725`) & `\label{fig:SBG_rod}` (`L714–715`):
  `canonicalConjugatedRod`, `rodTraceSeq_canonical_even`, `rodTraceSeq_canonical_antiperiodic`,
  `rodTraceSeq_canonical_periodic`, `rodTraceSeq_canonical_zero`, `rodTraceSeq_canonical_one`,
  `rodTraceSeq_canonical_two`, `erratum_rod_canonical_x2_sign`.

## Formalization Notes

* **Erratum 5 (`L723` of `main.tex`, `arXiv:2302.10063v1`)**:
  In the unlabelled equation for `x_2(\omega)` in the canonical configuration (`E_A = E_B = E`,
  `\rho_A = \rho_B = \rho`, `l_A = l_B = l`, `m = l = 1`) at `L723`, the paper writes
  `x_2(\omega) = 2\cos^2(\sqrt{Q_A}\omega l_A) + (A_A/A_B + A_B/A_A)\sin^2(\sqrt{Q_A}\omega l_A)`.
  Evaluating `\mathrm{tr}(T^B(\omega) T^A(\omega))` directly from `\eqref{Tmrod}` yields a minus
  sign on the sine-squared term,
  `x_2(\omega) = 2\cos^2(\sqrt{Q_A}\omega l_A) - (A_A/A_B + A_B/A_A)\sin^2(\sqrt{Q_A}\omega l_A)`,
  because the off-diagonal product of `(0, 1)` and `(1, 0)` entries in `T^B T^A` and `T^A T^B`
  carries a minus sign from the `(1, 0)` entry `-E_X A_X \omega \sqrt{Q_X} \sin(\sqrt{Q_X}\omega
  l_X)`. In particular, when `A_A = A_B` this reduces to `2(\cos^2\theta - \sin^2\theta) =
  2\cos(2\theta)`, matching `\mathrm{tr}((T^A)^2)`. The repaired identity is proved in
  `rodTraceSeq_canonical_two`, and `erratum_rod_canonical_x2_sign` gives an explicit numerical
  counterexample at the canonical parameter values of `\label{fig:SBG_rod}` (`E = 3.3e9`,
  `\rho = 1140`, `2 A_A = A_B` with `A_B = 1.963e-3`, `l = 0.07`, at
  `\omega = \pi / (2 \sqrt{\rho / E} l)`), where `rodTraceSeq 1 1 ... 2 ω = -5/2 < 0` while the
  plus-sign formula evaluates to `5/2 > 0`. (In `L714`, `20^{-3}` is a minor typographical slip
  for `10^{-3}`; note that `A_A/A_B + A_B/A_A = 5/2` holds for any `A_B > 0` with `2 A_A = A_B`.)
-/

@[expose] public section

namespace Papers.arxiv_2302_10063.StructuredRod

open PaperLib
open scoped Matrix MatrixGroups Topology

/-! ### 1. Helmholtz Equation and General Solution -/

section AxialWaveODE

/-- Reciprocal of the squared longitudinal wave speed `Q_X = ρ_X / E_X` in material `X`. -/
noncomputable def rodWaveCoeff (E ρ : ℝ) : ℝ := ρ / E

/-- Definitional expansion of `rodWaveCoeff`. -/
theorem rodWaveCoeff_def (E ρ : ℝ) : rodWaveCoeff E ρ = ρ / E := rfl

/-- General harmonic axial displacement
`u(z) = C₁ sin(√Q * ω * z) + C₂ cos(√Q * ω * z)` solving `u'' + Q ω² u = 0`. -/
noncomputable def rodDisp (Q ω C₁ C₂ z : ℝ) : ℝ :=
  C₁ * Real.sin (Real.sqrt Q * ω * z) + C₂ * Real.cos (Real.sqrt Q * ω * z)

/-- Definitional expansion of `rodDisp`. -/
theorem rodDisp_def (Q ω C₁ C₂ z : ℝ) :
    rodDisp Q ω C₁ C₂ z =
      C₁ * Real.sin (Real.sqrt Q * ω * z) + C₂ * Real.cos (Real.sqrt Q * ω * z) := rfl

/-- Evaluation of `rodDisp` at `z = 0`. -/
@[simp, grind =]
theorem rodDisp_zero (Q ω C₁ C₂ : ℝ) : rodDisp Q ω C₁ C₂ 0 = C₂ := by
  simp [rodDisp_def]

/-- First derivative of `rodDisp Q ω C₁ C₂` with respect to `z`. -/
theorem hasDerivAt_rodDisp (Q ω C₁ C₂ z : ℝ) :
    HasDerivAt (rodDisp Q ω C₁ C₂)
      (Real.sqrt Q * ω *
        (C₁ * Real.cos (Real.sqrt Q * ω * z) - C₂ * Real.sin (Real.sqrt Q * ω * z))) z := by
  have harg : HasDerivAt (fun t : ℝ ↦ Real.sqrt Q * ω * t) (Real.sqrt Q * ω) z := by
    simpa using (hasDerivAt_id z).const_mul (Real.sqrt Q * ω)
  have hsin := harg.sin.const_mul C₁
  have hcos := harg.cos.const_mul C₂
  rw [show rodDisp Q ω C₁ C₂ = fun t ↦
      C₁ * Real.sin (Real.sqrt Q * ω * t) + C₂ * Real.cos (Real.sqrt Q * ω * t) from
    funext (rodDisp_def Q ω C₁ C₂)]
  convert hsin.add hcos using 1
  ring

/-- Second derivative identity `u''(z) = -Q ω² u(z)` for `rodDisp` whenever `0 ≤ Q`. -/
theorem hasDerivAt_rodDisp_deriv {Q : ℝ} (hQ : 0 ≤ Q) (ω C₁ C₂ z : ℝ) :
    HasDerivAt
      (fun t ↦ Real.sqrt Q * ω *
        (C₁ * Real.cos (Real.sqrt Q * ω * t) - C₂ * Real.sin (Real.sqrt Q * ω * t)))
      (-Q * ω ^ 2 * rodDisp Q ω C₁ C₂ z) z := by
  have harg : HasDerivAt (fun t : ℝ ↦ Real.sqrt Q * ω * t) (Real.sqrt Q * ω) z := by
    simpa using (hasDerivAt_id z).const_mul (Real.sqrt Q * ω)
  have hdiff := ((harg.cos.const_mul C₁).sub (harg.sin.const_mul C₂)).const_mul (Real.sqrt Q * ω)
  convert hdiff using 1
  rw [rodDisp_def]
  have hsq : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ
  calc
    -Q * ω ^ 2 * (C₁ * Real.sin (Real.sqrt Q * ω * z) + C₂ * Real.cos (Real.sqrt Q * ω * z))
        = -Real.sqrt Q ^ 2 * ω ^ 2 *
            (C₁ * Real.sin (Real.sqrt Q * ω * z) + C₂ * Real.cos (Real.sqrt Q * ω * z)) := by
          rw [hsq]
    _ = Real.sqrt Q * ω *
          (C₁ * (-Real.sin (Real.sqrt Q * ω * z) * (Real.sqrt Q * ω)) -
            C₂ * (Real.cos (Real.sqrt Q * ω * z) * (Real.sqrt Q * ω))) := by ring

end AxialWaveODE

/-! ### 2. Single-Element Transfer Matrix and Boundary-Value Derivation -/

section TransferMatrixAndODE

/-- Single-element `SL(2, ℝ)` transfer matrix `T^X(ω)` of a uniform rod segment of Young's modulus
`E > 0`, cross-sectional area `A > 0`, density `ρ > 0`, and length `l`, extended continuously to
`ω = 0` by `Matrix.of ![![1, l / (E * A)], ![0, 1]]`. -/
noncomputable def rodElement (E A ρ l : ℝ) (hE : 0 < E) (hA : 0 < A) (hρ : 0 < ρ)
    (ω : ℝ) : SL(2, ℝ) :=
  ⟨if ω = 0 then
      Matrix.of ![![1, l / (E * A)], ![0, 1]]
    else
      Matrix.of
        ![![Real.cos (Real.sqrt (rodWaveCoeff E ρ) * ω * l),
            Real.sin (Real.sqrt (rodWaveCoeff E ρ) * ω * l) /
              (E * A * Real.sqrt (rodWaveCoeff E ρ) * ω)],
          ![-(E * A * ω * Real.sqrt (rodWaveCoeff E ρ) *
              Real.sin (Real.sqrt (rodWaveCoeff E ρ) * ω * l)),
            Real.cos (Real.sqrt (rodWaveCoeff E ρ) * ω * l)]],
    by
      split_ifs with hω
      · rw [Matrix.det_fin_two]; simp
      · rw [Matrix.det_fin_two]
        have hq : 0 < Real.sqrt (rodWaveCoeff E ρ) := Real.sqrt_pos.mpr (div_pos hρ hE)
        have hden : E * A * Real.sqrt (rodWaveCoeff E ρ) * ω ≠ 0 := by positivity
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        have htrig := Real.cos_sq_add_sin_sq (Real.sqrt (rodWaveCoeff E ρ) * ω * l)
        field_simp [hden]
        linear_combination htrig⟩

/-- Definitional expansion of the underlying matrix of `rodElement`. -/
theorem rodElement_def (E A ρ l : ℝ) (hE : 0 < E) (hA : 0 < A) (hρ : 0 < ρ) (ω : ℝ) :
    (rodElement E A ρ l hE hA hρ ω : Matrix (Fin 2) (Fin 2) ℝ) =
      if ω = 0 then
        Matrix.of ![![1, l / (E * A)], ![0, 1]]
      else
        Matrix.of
          ![![Real.cos (Real.sqrt (rodWaveCoeff E ρ) * ω * l),
              Real.sin (Real.sqrt (rodWaveCoeff E ρ) * ω * l) /
                (E * A * Real.sqrt (rodWaveCoeff E ρ) * ω)],
            ![-(E * A * ω * Real.sqrt (rodWaveCoeff E ρ) *
                Real.sin (Real.sqrt (rodWaveCoeff E ρ) * ω * l)),
              Real.cos (Real.sqrt (rodWaveCoeff E ρ) * ω * l)]] := rfl

/-- Explicit matrix formula for `rodElement` at `ω = 0`. -/
@[simp, grind =]
theorem rodElement_zero (E A ρ l : ℝ) (hE : 0 < E) (hA : 0 < A) (hρ : 0 < ρ) :
    (rodElement E A ρ l hE hA hρ 0 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![1, l / (E * A)], ![0, 1]] := by
  simp [rodElement_def]

/-- Explicit entrywise matrix formula for `rodElement` at nonzero frequency `ω ≠ 0`. -/
theorem rodElement_apply_ne_zero (E A ρ l : ℝ) (hE : 0 < E) (hA : 0 < A) (hρ : 0 < ρ)
    {ω : ℝ} (hω : ω ≠ 0) :
    (rodElement E A ρ l hE hA hρ ω : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of
        ![![Real.cos (Real.sqrt (rodWaveCoeff E ρ) * ω * l),
            Real.sin (Real.sqrt (rodWaveCoeff E ρ) * ω * l) /
              (E * A * Real.sqrt (rodWaveCoeff E ρ) * ω)],
          ![-(E * A * ω * Real.sqrt (rodWaveCoeff E ρ) *
              Real.sin (Real.sqrt (rodWaveCoeff E ρ) * ω * l)),
            Real.cos (Real.sqrt (rodWaveCoeff E ρ) * ω * l)]] := by
  simp [rodElement_def, hω]

/-- Frequency-reversal invariance of the single-element rod transfer matrix:
`rodElement E A ρ l hE hA hρ (-ω) = rodElement E A ρ l hE hA hρ ω` for all `ω : ℝ`. -/
theorem rodElement_neg (E A ρ l : ℝ) (hE : 0 < E) (hA : 0 < A) (hρ : 0 < ρ) (ω : ℝ) :
    rodElement E A ρ l hE hA hρ (-ω) = rodElement E A ρ l hE hA hρ ω := by
  ext i j
  by_cases hω : ω = 0
  · subst hω; simp
  · rw [rodElement_apply_ne_zero E A ρ l hE hA hρ (neg_ne_zero.mpr hω),
      rodElement_apply_ne_zero E A ρ l hE hA hρ hω]
    fin_cases i <;> fin_cases j <;> simp [mul_neg, neg_mul, Real.cos_neg, Real.sin_neg]

/-- Trace of a single-element rod transfer matrix:
`\mathrm{tr}(T^X(ω)) = 2 \cos(\sqrt{Q_X} \omega l_X)` for all `ω : ℝ`. -/
@[simp, grind =]
theorem rodElement_trace (E A ρ l : ℝ) (hE : 0 < E) (hA : 0 < A) (hρ : 0 < ρ) (ω : ℝ) :
    ((rodElement E A ρ l hE hA hρ ω : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      2 * Real.cos (Real.sqrt (rodWaveCoeff E ρ) * ω * l) := by
  by_cases hω : ω = 0
  · subst hω; rw [rodElement_zero, Matrix.trace_fin_two]; simp; norm_num
  · rw [rodElement_apply_ne_zero E A ρ l hE hA hρ hω, Matrix.trace_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- Continuity of `rodElement` at `ω = 0`: the entrywise limit along `𝓝[≠] 0` equals the
zero-frequency shear matrix `rodElement E A ρ l hE hA hρ 0`. -/
theorem rodElement_tendsto_zero (E A ρ l : ℝ) (hE : 0 < E) (hA : 0 < A) (hρ : 0 < ρ)
    (i j : Fin 2) :
    Filter.Tendsto
      (fun ω ↦ (rodElement E A ρ l hE hA hρ ω : Matrix (Fin 2) (Fin 2) ℝ) i j)
      (𝓝[≠] 0)
      (𝓝 ((rodElement E A ρ l hE hA hρ 0 : Matrix (Fin 2) (Fin 2) ℝ) i j)) := by
  set q : ℝ := Real.sqrt (rodWaveCoeff E ρ)
  have hq : 0 < q := Real.sqrt_pos.mpr (div_pos hρ hE)
  have hcos : Filter.Tendsto (fun ω : ℝ ↦ Real.cos (q * ω * l)) (𝓝[≠] 0) (𝓝 1) := by
    have hcont : Continuous (fun ω : ℝ ↦ Real.cos (q * ω * l)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  fin_cases i <;> fin_cases j
  · simp only [rodElement_zero, Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero]
    refine hcos.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω hω
    simp [rodElement_apply_ne_zero E A ρ l hE hA hρ hω, q]
  · simp only [rodElement_zero, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    by_cases hl : l = 0
    · subst hl
      simp only [zero_div]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ω hω
      simp [rodElement_apply_ne_zero E A ρ 0 hE hA hρ hω]
    · have hc : q * l ≠ 0 := mul_ne_zero hq.ne' hl
      have harg : Filter.Tendsto (fun ω : ℝ ↦ (q * l) * ω) (𝓝[≠] 0) (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hcont : Continuous (fun ω : ℝ ↦ (q * l) * ω) := by fun_prop
          simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ω hω
          exact mul_ne_zero hc hω
      have hlim := ((Real.tendsto_sin_div_nhdsNE_zero.comp harg).const_mul (l / (E * A)))
      rw [mul_one] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ω hω
      rw [rodElement_apply_ne_zero E A ρ l hE hA hρ hω]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Function.comp_apply]
      have hEA : E * A ≠ 0 := (mul_pos hE hA).ne'
      dsimp only [q] at hc hq ⊢
      rw [show Real.sqrt (rodWaveCoeff E ρ) * ω * l = Real.sqrt (rodWaveCoeff E ρ) * l * ω by ring]
      field_simp [hc, hq.ne', hEA, hω]
  · simp only [rodElement_zero, Fin.mk_one, Fin.zero_eta, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    have hcont : Continuous (fun ω : ℝ ↦ -(E * A * ω * q * Real.sin (q * ω * l))) := by fun_prop
    have hlim : Filter.Tendsto
        (fun ω : ℝ ↦ -(E * A * ω * q * Real.sin (q * ω * l))) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω hω
    simp [rodElement_apply_ne_zero E A ρ l hE hA hρ hω, q]
  · simp only [rodElement_zero, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    refine hcos.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω hω
    simp [rodElement_apply_ne_zero E A ρ l hE hA hρ hω, q]

/-- **ODE-to-transfer-matrix derivation**: any solution `(u, u')` of the harmonic axial wave
equation `u'' + (ρ / E) ω² u = 0` on `[0, l]` (`0 < l`) satisfies the boundary transfer relation
`[u(l), E A u'(l)]^T = T(ω) [u(0), E A u'(0)]^T`. -/
theorem rod_ode_boundary_transfer {E A ρ l : ℝ} (hE : 0 < E) (hA : 0 < A) (hρ : 0 < ρ)
    (hl : 0 < l) (ω : ℝ) {u u' : ℝ → ℝ}
    (hu : ∀ z ∈ Set.Icc 0 l, HasDerivWithinAt u (u' z) (Set.Icc 0 l) z)
    (hu' : ∀ z ∈ Set.Icc 0 l, HasDerivWithinAt u' (-(ρ / E) * ω ^ 2 * u z) (Set.Icc 0 l) z) :
    ![u l, E * A * u' l] =
      (rodElement E A ρ l hE hA hρ ω : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![u 0, E * A * u' 0] := by
  set Q : ℝ := rodWaveCoeff E ρ
  have hQ_pos : 0 < Q := div_pos hρ hE
  set q : ℝ := Real.sqrt Q
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hQ_pos
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 l := ⟨le_rfl, hl.le⟩
  have hl_mem : l ∈ Set.Icc 0 l := ⟨hl.le, le_rfl⟩
  by_cases hω : ω = 0
  · subst hω
    let v : ℝ → ℝ := fun z ↦ u 0 + u' 0 * z
    let v' : ℝ → ℝ := fun _ ↦ u' 0
    have hv : ∀ z, HasDerivAt v (v' z) z := fun z ↦ by
      simpa [v, v'] using ((hasDerivAt_id z).const_mul (u' 0)).const_add (u 0)
    have hdiff : ∀ z ∈ Set.Icc 0 l,
        HasDerivWithinAt (fun t ↦ (u t - v t, u' t - v' t))
          (u' z - v' z, 0) (Set.Icc 0 l) z := fun z hz ↦ by
      have hu'z : HasDerivWithinAt u' 0 (Set.Icc 0 l) z := by simpa using hu' z hz
      have h2 : HasDerivWithinAt (fun t ↦ u' t - v' t) (0 - 0) (Set.Icc 0 l) z :=
        hu'z.sub (hasDerivAt_const z (u' 0)).hasDerivWithinAt
      rw [sub_zero] at h2
      exact HasDerivWithinAt.prodMk ((hu z hz).sub (hv z).hasDerivWithinAt) h2
    have hbound : ∀ z ∈ Set.Icc 0 l,
        ‖(u' z - v' z, (0 : ℝ))‖ ≤ 1 * ‖(u z - v z, u' z - v' z)‖ + 0 := fun z _ ↦ by
      simp only [Prod.norm_def, Real.norm_eq_abs, abs_zero, one_mul, add_zero]
      exact max_le (le_max_right _ _) ((abs_nonneg _).trans (le_max_right _ _))
    have h0 : ‖(u 0 - v 0, u' 0 - v' 0)‖ ≤ 0 := by simp [v, v']
    have hg := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
      h0_mem hdiff h0 hbound l hl_mem
    rw [gronwallBound_ε0_δ0] at hg
    have hzero : (u l - v l, u' l - v' l) = 0 := norm_le_zero_iff.mp hg
    have hul : u l = u 0 + u' 0 * l := sub_eq_zero.mp (congrArg Prod.fst hzero)
    have hu'l : u' l = u' 0 := sub_eq_zero.mp (congrArg Prod.snd hzero)
    rw [rodElement_zero]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hEA : E * A ≠ 0 := (mul_pos hE hA).ne'
      rw [hul]; field_simp [hEA]
    · simp [hu'l]
  · set C₁ : ℝ := u' 0 / (q * ω)
    set C₂ : ℝ := u 0
    let v : ℝ → ℝ := rodDisp Q ω C₁ C₂
    let v' : ℝ → ℝ := fun z ↦ q * ω * (C₁ * Real.cos (q * ω * z) - C₂ * Real.sin (q * ω * z))
    have hdiff : ∀ z ∈ Set.Icc 0 l,
        HasDerivWithinAt (fun t ↦ (u t - v t, u' t - v' t))
          (u' z - v' z, -Q * ω ^ 2 * (u z - v z)) (Set.Icc 0 l) z := fun z hz ↦ by
      have hd1 := (hu z hz).sub (hasDerivAt_rodDisp Q ω C₁ C₂ z).hasDerivWithinAt
      have hd2 : HasDerivWithinAt (fun t ↦ u' t - v' t)
          (-Q * ω ^ 2 * (u z - v z)) (Set.Icc 0 l) z := by
        have hsub := (hu' z hz).sub (hasDerivAt_rodDisp_deriv hQ_pos.le ω C₁ C₂ z).hasDerivWithinAt
        convert hsub using 1
        have hQeq : ρ / E = Q := rfl
        rw [hQeq]; ring
      exact HasDerivWithinAt.prodMk hd1 hd2
    have hbound : ∀ z ∈ Set.Icc 0 l,
        ‖(u' z - v' z, -Q * ω ^ 2 * (u z - v z))‖ ≤
          max 1 (Q * ω ^ 2) * ‖(u z - v z, u' z - v' z)‖ + 0 := fun z _ ↦ by
      simp only [Prod.norm_def, Real.norm_eq_abs, add_zero]
      apply max_le
      · exact (le_max_right _ _).trans
          (le_mul_of_one_le_left (le_max_of_le_left (abs_nonneg _)) (le_max_left _ _))
      · have hmul : |-Q * ω ^ 2 * (u z - v z)| = (Q * ω ^ 2) * |u z - v z| := by
          rw [show -Q * ω ^ 2 * (u z - v z) = -(Q * ω ^ 2 * (u z - v z)) by ring,
            abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hQ_pos.le (sq_nonneg ω))]
        rw [hmul]
        exact mul_le_mul (le_max_right 1 (Q * ω ^ 2)) (le_max_left _ _)
          (abs_nonneg _) (le_trans zero_le_one (le_max_left 1 (Q * ω ^ 2)))
    have hqω : q * ω ≠ 0 := mul_ne_zero hq_pos.ne' hω
    have h0 : ‖(u 0 - v 0, u' 0 - v' 0)‖ ≤ 0 := by
      have hv0 : v 0 = u 0 := rodDisp_zero Q ω C₁ C₂
      have hv'0 : v' 0 = u' 0 := by
        simp only [v', mul_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero, C₁]
        field_simp [hqω]
      simp [hv0, hv'0]
    have hg := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
      h0_mem hdiff h0 hbound l hl_mem
    rw [gronwallBound_ε0_δ0] at hg
    have hzero : (u l - v l, u' l - v' l) = 0 := norm_le_zero_iff.mp hg
    have hul : u l = v l := sub_eq_zero.mp (congrArg Prod.fst hzero)
    have hu'l : u' l = v' l := sub_eq_zero.mp (congrArg Prod.snd hzero)
    rw [rodElement_apply_ne_zero E A ρ l hE hA hρ hω]
    have hq' : Real.sqrt (rodWaveCoeff E ρ) ≠ 0 := hq_pos.ne'
    have hEA : E * A ≠ 0 := (mul_pos hE hA).ne'
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hul]; simp only [v, rodDisp_def, C₁, C₂, q, Q]
      field_simp [hEA, hq', hω]; ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hu'l]; simp only [v', C₁, C₂, q, Q]
      field_simp [hq', hω]; ring

end TransferMatrixAndODE

/-! ### 3. Generalised Fibonacci Rod Transfer Matrices, Traces, and Bloch Gaps -/

section RodTransferAndTrace

variable (m_fib l_fib : ℕ)
  (E_A A_A ρ_A l_A : ℝ) (hE_A : 0 < E_A) (hA_A : 0 < A_A) (hρ_A : 0 < ρ_A)
  (E_B A_B ρ_B l_B : ℝ) (hE_B : 0 < E_B) (hA_B : 0 < A_B) (hρ_B : 0 < ρ_B)

/-- Frequency-dependent `SL(2, ℝ)` transfer matrix `T_n(ω)` of the `n`-th generalised Fibonacci
structured rod cell. -/
noncomputable def rodTransfer (n : ℕ) (ω : ℝ) : SL(2, ℝ) :=
  transferCell m_fib l_fib
    (rodElement E_A A_A ρ_A l_A hE_A hA_A hρ_A)
    (rodElement E_B A_B ρ_B l_B hE_B hA_B hρ_B) n ω

/-- Definitional expansion of `rodTransfer`. -/
theorem rodTransfer_def (n : ℕ) (ω : ℝ) :
    rodTransfer m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A E_B A_B ρ_B l_B hE_B hA_B hρ_B n ω =
      transferCell m_fib l_fib
        (rodElement E_A A_A ρ_A l_A hE_A hA_A hρ_A)
        (rodElement E_B A_B ρ_B l_B hE_B hA_B hρ_B) n ω := rfl

/-- At `n = 0`, `rodTransfer` equals the single-element matrix for phase `B`. -/
@[simp, grind =]
theorem rodTransfer_zero (ω : ℝ) :
    rodTransfer m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A E_B A_B ρ_B l_B hE_B hA_B hρ_B 0 ω =
      rodElement E_B A_B ρ_B l_B hE_B hA_B hρ_B ω := by
  rw [rodTransfer_def, transferCell_zero]

/-- At `n = 1`, `rodTransfer` equals the single-element matrix for phase `A`. -/
@[simp, grind =]
theorem rodTransfer_one (ω : ℝ) :
    rodTransfer m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A E_B A_B ρ_B l_B hE_B hA_B hρ_B 1 ω =
      rodElement E_A A_A ρ_A l_A hE_A hA_A hρ_A ω := by
  rw [rodTransfer_def, transferCell_one]

/-- Contravariant matrix recurrence `T_{n+2}(ω) = T_n(ω)^{l_fib} * T_{n+1}(ω)^{m_fib}` for
`rodTransfer`. -/
theorem rodTransfer_add_two (n : ℕ) (ω : ℝ) :
    rodTransfer m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A
        E_B A_B ρ_B l_B hE_B hA_B hρ_B (n + 2) ω =
      rodTransfer m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A
          E_B A_B ρ_B l_B hE_B hA_B hρ_B n ω ^ l_fib *
        rodTransfer m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A
          E_B A_B ρ_B l_B hE_B hA_B hρ_B (n + 1) ω ^ m_fib := by
  rw [rodTransfer_def, transferCell_add_two]; rfl

/-- Frequency-reversal invariance of `rodTransfer`. -/
theorem rodTransfer_neg (n : ℕ) (ω : ℝ) :
    rodTransfer m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A
        E_B A_B ρ_B l_B hE_B hA_B hρ_B n (-ω) =
      rodTransfer m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A
        E_B A_B ρ_B l_B hE_B hA_B hρ_B n ω := by
  simp only [rodTransfer_def, transferCell_def, rodElement_neg]

/-- Frequency-dependent trace sequence `x_n(ω) = \mathrm{tr}(T_n(ω))` of the `n`-th generalised
Fibonacci structured rod cell. -/
noncomputable def rodTraceSeq (n : ℕ) (ω : ℝ) : ℝ :=
  traceSeq m_fib l_fib
    (rodElement E_A A_A ρ_A l_A hE_A hA_A hρ_A)
    (rodElement E_B A_B ρ_B l_B hE_B hA_B hρ_B) n ω

/-- Definitional expansion of `rodTraceSeq`. -/
theorem rodTraceSeq_def (n : ℕ) (ω : ℝ) :
    rodTraceSeq m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A E_B A_B ρ_B l_B hE_B hA_B hρ_B n ω =
      traceSeq m_fib l_fib
        (rodElement E_A A_A ρ_A l_A hE_A hA_A hρ_A)
        (rodElement E_B A_B ρ_B l_B hE_B hA_B hρ_B) n ω := rfl

/-- Characterization of `rodTraceSeq` as the trace of `rodTransfer`. -/
theorem rodTraceSeq_eq_trace_rodTransfer (n : ℕ) (ω : ℝ) :
    rodTraceSeq m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A E_B A_B ρ_B l_B hE_B hA_B hρ_B n ω =
      ((rodTransfer m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A
        E_B A_B ρ_B l_B hE_B hA_B hρ_B n ω : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  rw [rodTraceSeq_def, rodTransfer_def, traceSeq_eq_trace_transferCell]

/-- At `n = 0`, `rodTraceSeq` equals `\mathrm{tr}(T^B(ω))`. -/
@[simp, grind =]
theorem rodTraceSeq_zero (ω : ℝ) :
    rodTraceSeq m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A E_B A_B ρ_B l_B hE_B hA_B hρ_B 0 ω =
      ((rodElement E_B A_B ρ_B l_B hE_B hA_B hρ_B ω : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ).trace := by
  rw [rodTraceSeq_def, traceSeq_zero]

/-- At `n = 1`, `rodTraceSeq` equals `\mathrm{tr}(T^A(ω))`. -/
@[simp, grind =]
theorem rodTraceSeq_one (ω : ℝ) :
    rodTraceSeq m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A E_B A_B ρ_B l_B hE_B hA_B hρ_B 1 ω =
      ((rodElement E_A A_A ρ_A l_A hE_A hA_A hρ_A ω : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ).trace := by
  rw [rodTraceSeq_def, traceSeq_one]

/-- Frequency-reversal symmetry of `rodTraceSeq` for arbitrary two-phase structured rods. -/
theorem rodTraceSeq_neg (n : ℕ) (ω : ℝ) :
    rodTraceSeq m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A
        E_B A_B ρ_B l_B hE_B hA_B hρ_B n (-ω) =
      rodTraceSeq m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A
        E_B A_B ρ_B l_B hE_B hA_B hρ_B n ω := by
  rw [rodTraceSeq_eq_trace_rodTransfer, rodTraceSeq_eq_trace_rodTransfer, rodTransfer_neg]

/-- State propagation across the `n`-th generalised Fibonacci structured rod cell:
sequential multiplication by `rodElement` along `List.genFibWord m_fib l_fib n` equals left
multiplication by `rodTransfer`. -/
theorem rod_propagateWord_genFibWord (n : ℕ) (ω : ℝ) (u₀ : Fin 2 → ℝ) :
    propagateWord
        (rodElement E_A A_A ρ_A l_A hE_A hA_A hρ_A ω : Matrix (Fin 2) (Fin 2) ℝ)
        (rodElement E_B A_B ρ_B l_B hE_B hA_B hρ_B ω : Matrix (Fin 2) (Fin 2) ℝ)
        (List.genFibWord m_fib l_fib n) u₀ =
      (rodTransfer m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A
        E_B A_B ρ_B l_B hE_B hA_B hρ_B n ω : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u₀ := by
  rw [rodTransfer_def]
  exact propagateWord_genFibWord m_fib l_fib
    (rodElement E_A A_A ρ_A l_A hE_A hA_A hρ_A)
    (rodElement E_B A_B ρ_B l_B hE_B hA_B hρ_B) n ω u₀

/-- **Floquet–Bloch dispersion relation for structured rods**: a nonzero complex Bloch mode exists
at wavenumber `K` and cell length `L` if and only if `\cos(K L) = \frac{1}{2} x_n(\omega)`. -/
theorem rod_blochMode_dispersion_iff (n : ℕ) (ω L K : ℝ) :
    (∃ u : Fin 2 → ℂ, u ≠ 0 ∧
        complexTransfer
            (rodTransfer m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A
              E_B A_B ρ_B l_B hE_B hA_B hρ_B n ω) *ᵥ u =
          Complex.exp (Complex.I * K * L) • u) ↔
      Real.cos (K * L) =
        (1 / 2 : ℝ) *
          rodTraceSeq m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A
            E_B A_B ρ_B l_B hE_B hA_B hρ_B n ω := by
  rw [rodTraceSeq_eq_trace_rodTransfer]
  exact blochMode_dispersion_iff _ L K

end RodTransferAndTrace

section RodCellAndBlochGaps

/-- Total physical length `L_n` of the `n`-th generalised Fibonacci rod unit cell. -/
noncomputable def rodCellLength (m_fib l_fib : ℕ) (l_A l_B : ℝ) (n : ℕ) : ℝ :=
  ((List.genFibWord m_fib l_fib n).count true : ℝ) * l_A +
    ((List.genFibWord m_fib l_fib n).count false : ℝ) * l_B

/-- Definitional expansion of `rodCellLength`. -/
theorem rodCellLength_def (m_fib l_fib : ℕ) (l_A l_B : ℝ) (n : ℕ) :
    rodCellLength m_fib l_fib l_A l_B n =
      ((List.genFibWord m_fib l_fib n).count true : ℝ) * l_A +
        ((List.genFibWord m_fib l_fib n).count false : ℝ) * l_B := rfl

/-- Whenever `1 ≤ m_fib ∨ 1 ≤ l_fib` and `0 < l_A`, `0 < l_B`, the unit cell length
`rodCellLength m_fib l_fib l_A l_B n` is strictly positive. -/
theorem rodCellLength_pos {m_fib l_fib : ℕ} (hml : 1 ≤ m_fib ∨ 1 ≤ l_fib)
    {l_A l_B : ℝ} (hl_A : 0 < l_A) (hl_B : 0 < l_B) (n : ℕ) :
    0 < rodCellLength m_fib l_fib l_A l_B n := by
  rw [rodCellLength_def]
  have hsum := List.count_true_add_count_false_genFibWord m_fib l_fib n
  have hpos := Nat.genFib_pos hml n
  have hne : 0 < (List.genFibWord m_fib l_fib n).count true ∨
      0 < (List.genFibWord m_fib l_fib n).count false := by omega
  rcases hne with ht | hf
  · have h1 : 0 < ((List.genFibWord m_fib l_fib n).count true : ℝ) * l_A :=
      mul_pos (Nat.cast_pos.mpr ht) hl_A
    have h2 : 0 ≤ ((List.genFibWord m_fib l_fib n).count false : ℝ) * l_B :=
      mul_nonneg (Nat.cast_nonneg _) hl_B.le
    linarith
  · have h1 : 0 ≤ ((List.genFibWord m_fib l_fib n).count true : ℝ) * l_A :=
      mul_nonneg (Nat.cast_nonneg _) hl_A.le
    have h2 : 0 < ((List.genFibWord m_fib l_fib n).count false : ℝ) * l_B :=
      mul_pos (Nat.cast_pos.mpr hf) hl_B
    linarith

/-- **Band-gap criterion for structured rods**: when `1 ≤ m_fib ∨ 1 ≤ l_fib`, `0 < l_A`, and
`0 < l_B`, `2 < |rodTraceSeq ... n ω|` holds if and only if the `n`-th periodic rod approximant
admits no real Floquet–Bloch mode at cell length `rodCellLength m_fib l_fib l_A l_B n`. -/
theorem rod_bandGap_iff_no_real_blochMode {m_fib l_fib : ℕ} (hml : 1 ≤ m_fib ∨ 1 ≤ l_fib)
    (E_A A_A ρ_A : ℝ) {l_A : ℝ} (hE_A : 0 < E_A) (hA_A : 0 < A_A) (hρ_A : 0 < ρ_A)
    (hl_A : 0 < l_A)
    (E_B A_B ρ_B : ℝ) {l_B : ℝ} (hE_B : 0 < E_B) (hA_B : 0 < A_B) (hρ_B : 0 < ρ_B)
    (hl_B : 0 < l_B) (n : ℕ) (ω : ℝ) :
    2 < |rodTraceSeq m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A
        E_B A_B ρ_B l_B hE_B hA_B hρ_B n ω| ↔
      ¬ ∃ K : ℝ, ∃ u : Fin 2 → ℂ, u ≠ 0 ∧
        complexTransfer
            (rodTransfer m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A
              E_B A_B ρ_B l_B hE_B hA_B hρ_B n ω) *ᵥ u =
          Complex.exp (Complex.I * K * rodCellLength m_fib l_fib l_A l_B n) • u := by
  rw [rodTraceSeq_eq_trace_rodTransfer]
  exact bandGap_iff_no_real_blochMode (rodCellLength_pos hml hl_A hl_B n).ne'

/-- Any frequency in the super band gap `superBandGap (rodTraceSeq ...) N` admits no real
Floquet–Bloch mode in any periodic rod approximant `n ≥ N`. -/
theorem rod_superBandGap_no_real_blochMode {m_fib l_fib : ℕ} (hml : 1 ≤ m_fib ∨ 1 ≤ l_fib)
    (E_A A_A ρ_A : ℝ) {l_A : ℝ} (hE_A : 0 < E_A) (hA_A : 0 < A_A) (hρ_A : 0 < ρ_A)
    (hl_A : 0 < l_A)
    (E_B A_B ρ_B : ℝ) {l_B : ℝ} (hE_B : 0 < E_B) (hA_B : 0 < A_B) (hρ_B : 0 < ρ_B)
    (hl_B : 0 < l_B) {N : ℕ} {ω : ℝ}
    (hω : ω ∈ superBandGap
      (rodTraceSeq m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A
        E_B A_B ρ_B l_B hE_B hA_B hρ_B) N) :
    ∀ n, N ≤ n →
      ¬ ∃ K : ℝ, ∃ u : Fin 2 → ℂ, u ≠ 0 ∧
        complexTransfer
            (rodTransfer m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A
              E_B A_B ρ_B l_B hE_B hA_B hρ_B n ω) *ᵥ u =
          Complex.exp (Complex.I * K * rodCellLength m_fib l_fib l_A l_B n) • u :=
  fun n hn ↦
    (rod_bandGap_iff_no_real_blochMode hml E_A A_A ρ_A hE_A hA_A hρ_A hl_A
      E_B A_B ρ_B hE_B hA_B hρ_B hl_B n ω).mp
      ((mem_superBandGap_iff _ N ω).mp hω n hn)

end RodCellAndBlochGaps

/-! ### 4. Canonical Configuration Periodicity and Erratum 5 -/

section CanonicalConfiguration

/-- Frequency-independent conjugated transfer matrix at phase angle `θ`:
`diag(1, ω⁻¹) * T^X(ω) * diag(1, ω)` for `θ = √(ρ/E) * ω * l`. -/
noncomputable def canonicalConjugatedRod (E A ρ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![Real.cos θ, Real.sin θ / (E * A * Real.sqrt (rodWaveCoeff E ρ))],
      ![-(E * A * Real.sqrt (rodWaveCoeff E ρ) * Real.sin θ), Real.cos θ]]

/-- Definitional expansion of `canonicalConjugatedRod`. -/
theorem canonicalConjugatedRod_def (E A ρ θ : ℝ) :
    canonicalConjugatedRod E A ρ θ =
      Matrix.of
        ![![Real.cos θ, Real.sin θ / (E * A * Real.sqrt (rodWaveCoeff E ρ))],
          ![-(E * A * Real.sqrt (rodWaveCoeff E ρ) * Real.sin θ), Real.cos θ]] := rfl

private noncomputable def diagScale (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, ω]]

private lemma diagScale_inv_mul_self {ω : ℝ} (hω : ω ≠ 0) :
    diagScale ω⁻¹ * diagScale ω = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagScale, Matrix.mul_apply, Fin.sum_univ_two, hω]

private lemma diagScale_mul_inv_self {ω : ℝ} (hω : ω ≠ 0) :
    diagScale ω * diagScale ω⁻¹ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagScale, Matrix.mul_apply, Fin.sum_univ_two, hω]

private lemma conj_rodElement_eq_canonicalConjugatedRod (E A ρ l : ℝ)
    (hE : 0 < E) (hA : 0 < A) (hρ : 0 < ρ) {ω : ℝ} (hω : ω ≠ 0) :
    diagScale ω⁻¹ * (rodElement E A ρ l hE hA hρ ω : Matrix (Fin 2) (Fin 2) ℝ) * diagScale ω =
      canonicalConjugatedRod E A ρ (Real.sqrt (rodWaveCoeff E ρ) * ω * l) := by
  rw [rodElement_apply_ne_zero E A ρ l hE hA hρ hω, canonicalConjugatedRod_def]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [diagScale, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      diagScale, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero, zero_mul, zero_add]
    field_simp [hω]
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      diagScale, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, zero_mul, zero_add, mul_one, mul_zero, add_zero]
    field_simp [hω]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, diagScale,
      Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      zero_mul, zero_add, mul_zero]
    rw [mul_right_comm, inv_mul_cancel₀ hω, one_mul]

private lemma canonicalConjugatedRod_add_pi (E A ρ θ : ℝ) :
    canonicalConjugatedRod E A ρ (θ + Real.pi) = -canonicalConjugatedRod E A ρ θ := by
  rw [canonicalConjugatedRod_def, canonicalConjugatedRod_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Real.cos_add_pi, Real.sin_add_pi, neg_div]

private lemma coe_list_prod_sl (L : List SL(2, ℝ)) :
    ((L.prod : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (L.map fun g : SL(2, ℝ) ↦ (g : Matrix (Fin 2) (Fin 2) ℝ)).prod := by
  induction L with
  | nil => simp
  | cons g gs ih => simp [Matrix.SpecialLinearGroup.coe_mul, ih]

private lemma coe_rodTransfer_eq_list_prod (m_fib l_fib : ℕ)
    (E_A A_A ρ_A l_A : ℝ) (hE_A : 0 < E_A) (hA_A : 0 < A_A) (hρ_A : 0 < ρ_A)
    (E_B A_B ρ_B l_B : ℝ) (hE_B : 0 < E_B) (hA_B : 0 < A_B) (hρ_B : 0 < ρ_B)
    (n : ℕ) (ω : ℝ) :
    (rodTransfer m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A
      E_B A_B ρ_B l_B hE_B hA_B hρ_B n ω : Matrix (Fin 2) (Fin 2) ℝ) =
      ((List.genFibWord m_fib l_fib n).reverse.map fun b ↦
        if b then
          (rodElement E_A A_A ρ_A l_A hE_A hA_A hρ_A ω : Matrix (Fin 2) (Fin 2) ℝ)
        else
          (rodElement E_B A_B ρ_B l_B hE_B hA_B hρ_B ω : Matrix (Fin 2) (Fin 2) ℝ)).prod := by
  rw [rodTransfer_def, transferCell_def, Matrix.SpecialLinearGroup.genFibTransfer_def,
    Matrix.SpecialLinearGroup.evalTransferWord_def, coe_list_prod_sl, List.map_map]
  congr 1
  refine List.map_congr_left fun b _ ↦ ?_
  cases b <;> rfl

private lemma list_prod_conj_diagScale {ω : ℝ} (hω : ω ≠ 0) (L : List (Matrix (Fin 2) (Fin 2) ℝ)) :
    diagScale ω⁻¹ * L.prod * diagScale ω =
      (L.map (fun M ↦ diagScale ω⁻¹ * M * diagScale ω)).prod := by
  induction L with
  | nil => simp [diagScale_inv_mul_self hω]
  | cons M Ms ih =>
    simp only [List.prod_cons, List.map_cons]
    calc
      diagScale ω⁻¹ * (M * Ms.prod) * diagScale ω
          = (diagScale ω⁻¹ * M * diagScale ω) * (diagScale ω⁻¹ * Ms.prod * diagScale ω) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (diagScale ω) (diagScale ω⁻¹),
                diagScale_mul_inv_self hω, Matrix.one_mul]
      _ = (diagScale ω⁻¹ * M * diagScale ω) *
            (Ms.map (fun N ↦ diagScale ω⁻¹ * N * diagScale ω)).prod := by rw [ih]

private lemma list_prod_neg {α : Type*} [Ring α] (L : List α) :
    (L.map Neg.neg).prod = (-1 : α) ^ L.length * L.prod := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih]
    calc
      -a * ((-1 : α) ^ as.length * as.prod)
          = (-1 : α) * (a * (-1 : α) ^ as.length) * as.prod := by
            rw [← neg_one_mul a]; simp only [mul_assoc]
      _ = (-1 : α) * ((-1 : α) ^ as.length * a) * as.prod := by
            rw [((Commute.neg_one_left a).pow_left as.length).eq]
      _ = (-1 : α) ^ (as.length + 1) * (a * as.prod) := by
            rw [pow_succ']; simp only [mul_assoc]

private lemma trace_rodTransfer_zero_freq (m_fib l_fib : ℕ)
    (E_A A_A ρ_A l_A : ℝ) (hE_A : 0 < E_A) (hA_A : 0 < A_A) (hρ_A : 0 < ρ_A)
    (E_B A_B ρ_B l_B : ℝ) (hE_B : 0 < E_B) (hA_B : 0 < A_B) (hρ_B : 0 < ρ_B)
    (n : ℕ) :
    ((rodTransfer m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A
      E_B A_B ρ_B l_B hE_B hA_B hρ_B n 0 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
  have hstep : ∀ x c : ℝ,
      Matrix.of ![![1, x], ![0, 1]] * Matrix.of ![![1, c], ![0, 1]] =
        Matrix.of ![![1, x + c], ![0, 1]] := fun x c ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  have hprod : ∀ (L : List Bool), ∃ c : ℝ,
      ((L.map fun b ↦
        if b then (rodElement E_A A_A ρ_A l_A hE_A hA_A hρ_A 0 : Matrix (Fin 2) (Fin 2) ℝ)
        else (rodElement E_B A_B ρ_B l_B hE_B hA_B hρ_B 0 : Matrix (Fin 2) (Fin 2) ℝ)).prod) =
        Matrix.of ![![1, c], ![0, 1]] := by
    intro L
    induction L with
    | nil => refine ⟨0, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    | cons b bs ih =>
      obtain ⟨c, hc⟩ := ih
      cases b
      · refine ⟨l_B / (E_B * A_B) + c, ?_⟩
        simp only [List.map_cons, List.prod_cons, Bool.false_eq_true, ↓reduceIte]
        rw [hc, rodElement_zero, hstep]
      · refine ⟨l_A / (E_A * A_A) + c, ?_⟩
        simp only [List.map_cons, List.prod_cons, ↓reduceIte]
        rw [hc, rodElement_zero, hstep]
  obtain ⟨c, hc⟩ := hprod (List.genFibWord m_fib l_fib n).reverse
  rw [coe_rodTransfer_eq_list_prod, hc, Matrix.trace_fin_two]; norm_num

private lemma rodElement_pi_div (E A ρ l : ℝ) (hE : 0 < E) (hA : 0 < A) (hρ : 0 < ρ)
    (hl : 0 < l) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    rodElement E A ρ l hE hA hρ (sgn * Real.pi / (Real.sqrt (rodWaveCoeff E ρ) * l)) = -1 := by
  have hq : 0 < Real.sqrt (rodWaveCoeff E ρ) := Real.sqrt_pos.mpr (div_pos hρ hE)
  have hω : sgn * Real.pi / (Real.sqrt (rodWaveCoeff E ρ) * l) ≠ 0 := by
    rcases hsgn with rfl | rfl <;>
      exact div_ne_zero (by simp [Real.pi_ne_zero]) (mul_ne_zero hq.ne' hl.ne')
  ext i j
  rw [rodElement_apply_ne_zero E A ρ l hE hA hρ hω]
  have harg : Real.sqrt (rodWaveCoeff E ρ) *
      (sgn * Real.pi / (Real.sqrt (rodWaveCoeff E ρ) * l)) * l = sgn * Real.pi := by
    field_simp [hq.ne', hl.ne']
  rw [harg]
  rcases hsgn with rfl | rfl <;> fin_cases i <;> fin_cases j <;> simp [Real.cos_pi, Real.sin_pi]

private lemma trace_rodTransfer_pi_div (m_fib l_fib n : ℕ)
    {E A_A A_B ρ l : ℝ} (hE : 0 < E) (hA_A : 0 < A_A) (hA_B : 0 < A_B) (hρ : 0 < ρ)
    (hl : 0 < l) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ((rodTransfer m_fib l_fib E A_A ρ l hE hA_A hρ E A_B ρ l hE hA_B hρ n
        (sgn * Real.pi / (Real.sqrt (rodWaveCoeff E ρ) * l)) : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ).trace = (-1 : ℝ) ^ Nat.genFib m_fib l_fib n * 2 := by
  rw [coe_rodTransfer_eq_list_prod]
  have hA := rodElement_pi_div E A_A ρ l hE hA_A hρ hl sgn hsgn
  have hB := rodElement_pi_div E A_B ρ l hE hA_B hρ hl sgn hsgn
  have hmap :
      ((List.genFibWord m_fib l_fib n).reverse.map fun b ↦
        if b then
          (rodElement E A_A ρ l hE hA_A hρ
            (sgn * Real.pi / (Real.sqrt (rodWaveCoeff E ρ) * l)) : Matrix (Fin 2) (Fin 2) ℝ)
        else
          (rodElement E A_B ρ l hE hA_B hρ
            (sgn * Real.pi / (Real.sqrt (rodWaveCoeff E ρ) * l)) :
              Matrix (Fin 2) (Fin 2) ℝ)) =
        List.replicate (Nat.genFib m_fib l_fib n) (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine List.ext_getElem (by simp [List.length_genFibWord]) fun i hi1 _ ↦ ?_
    have hi : i < (List.genFibWord m_fib l_fib n).reverse.length := by simpa using hi1
    simp only [List.getElem_map, List.getElem_replicate]
    cases (List.genFibWord m_fib l_fib n).reverse[i]
    · simp [hB]
    · simp [hA]
  rw [hmap, List.prod_replicate, ← neg_one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ), smul_pow,
    one_pow, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  norm_num

private lemma trace_rodTransfer_canonical_ne_zero (m_fib l_fib n : ℕ)
    {E A_A A_B ρ l : ℝ} (hE : 0 < E) (hA_A : 0 < A_A) (hA_B : 0 < A_B) (hρ : 0 < ρ)
    {u : ℝ} (hu : u ≠ 0) :
    ((rodTransfer m_fib l_fib E A_A ρ l hE hA_A hρ E A_B ρ l hE hA_B hρ n u :
        SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      (((List.genFibWord m_fib l_fib n).reverse.map fun b ↦
        canonicalConjugatedRod E (if b then A_A else A_B) ρ
          (Real.sqrt (rodWaveCoeff E ρ) * u * l)).prod).trace := by
  have htr :
      ((rodTransfer m_fib l_fib E A_A ρ l hE hA_A hρ E A_B ρ l hE hA_B hρ n u :
          SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
        (diagScale u⁻¹ *
          (rodTransfer m_fib l_fib E A_A ρ l hE hA_A hρ E A_B ρ l hE hA_B hρ n u :
            Matrix (Fin 2) (Fin 2) ℝ) *
          diagScale u).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, diagScale_mul_inv_self hu, Matrix.one_mul]
  rw [htr, coe_rodTransfer_eq_list_prod, list_prod_conj_diagScale hu, List.map_map]
  congr 2
  refine List.map_congr_left fun b _ ↦ ?_
  cases b <;> simp [conj_rodElement_eq_canonicalConjugatedRod E _ ρ l hE _ hρ hu]

/-- Symmetry of `rodTraceSeq` under frequency reflection `ω ↦ -ω` in the canonical
configuration (`E_A = E_B = E`, `ρ_A = ρ_B = ρ`, `l_A = l_B = l`). -/
theorem rodTraceSeq_canonical_even (m_fib l_fib n : ℕ)
    {E A_A A_B ρ l : ℝ} (hE : 0 < E) (hA_A : 0 < A_A) (hA_B : 0 < A_B) (hρ : 0 < ρ)
    (ω : ℝ) :
    rodTraceSeq m_fib l_fib E A_A ρ l hE hA_A hρ E A_B ρ l hE hA_B hρ n (-ω) =
      rodTraceSeq m_fib l_fib E A_A ρ l hE hA_A hρ E A_B ρ l hE hA_B hρ n ω :=
  rodTraceSeq_neg m_fib l_fib E A_A ρ l hE hA_A hρ E A_B ρ l hE hA_B hρ n ω

/-- **Half-period antiperiodicity in the canonical configuration**: shifting `ω` by
`π / (√(ρ / E) * l)` multiplies `rodTraceSeq ... n ω` by `(-1) ^ (Nat.genFib m_fib l_fib n)`
for all `m_fib, l_fib, n : ℕ` and all `ω : ℝ`. -/
theorem rodTraceSeq_canonical_antiperiodic (m_fib l_fib n : ℕ)
    {E A_A A_B ρ l : ℝ} (hE : 0 < E) (hA_A : 0 < A_A) (hA_B : 0 < A_B) (hρ : 0 < ρ)
    (hl : 0 < l) (ω : ℝ) :
    rodTraceSeq m_fib l_fib E A_A ρ l hE hA_A hρ E A_B ρ l hE hA_B hρ n
        (ω + Real.pi / (Real.sqrt (ρ / E) * l)) =
      (-1 : ℝ) ^ Nat.genFib m_fib l_fib n *
        rodTraceSeq m_fib l_fib E A_A ρ l hE hA_A hρ E A_B ρ l hE hA_B hρ n ω := by
  rw [rodTraceSeq_eq_trace_rodTransfer, rodTraceSeq_eq_trace_rodTransfer]
  set q : ℝ := Real.sqrt (rodWaveCoeff E ρ)
  have hq : 0 < q := Real.sqrt_pos.mpr (div_pos hρ hE)
  set ω' : ℝ := ω + Real.pi / (q * l)
  change ((rodTransfer m_fib l_fib E A_A ρ l hE hA_A hρ E A_B ρ l hE hA_B hρ n ω' : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ).trace =
    (-1 : ℝ) ^ Nat.genFib m_fib l_fib n *
      ((rodTransfer m_fib l_fib E A_A ρ l hE hA_A hρ E A_B ρ l hE hA_B hρ n ω : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ).trace
  by_cases hω : ω = 0
  · subst hω
    have hω' : ω' = 1 * Real.pi / (q * l) := by simp [ω']
    rw [hω', trace_rodTransfer_pi_div m_fib l_fib n hE hA_A hA_B hρ hl 1 (Or.inl rfl),
      trace_rodTransfer_zero_freq]
  · by_cases hω' : ω' = 0
    · have hω_neg : ω = (-1) * Real.pi / (q * l) := by
        dsimp [ω'] at hω'
        linarith [show (-1 : ℝ) * Real.pi / (q * l) = -(Real.pi / (q * l)) by ring]
      rw [hω', trace_rodTransfer_zero_freq, hω_neg,
        trace_rodTransfer_pi_div m_fib l_fib n hE hA_A hA_B hρ hl (-1) (Or.inr rfl),
        ← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _), one_mul]
    · rw [trace_rodTransfer_canonical_ne_zero m_fib l_fib n hE hA_A hA_B hρ hω',
        trace_rodTransfer_canonical_ne_zero m_fib l_fib n hE hA_A hA_B hρ hω]
      have harg : Real.sqrt (rodWaveCoeff E ρ) * ω' * l =
          Real.sqrt (rodWaveCoeff E ρ) * ω * l + Real.pi := by
        have hq' : Real.sqrt (rodWaveCoeff E ρ) ≠ 0 := hq.ne'
        dsimp [ω', q]; field_simp [hq', hl.ne']
      have hmap :
          ((List.genFibWord m_fib l_fib n).reverse.map fun b ↦
              canonicalConjugatedRod E (if b then A_A else A_B) ρ
                (Real.sqrt (rodWaveCoeff E ρ) * ω' * l)) =
            ((List.genFibWord m_fib l_fib n).reverse.map fun b ↦
              canonicalConjugatedRod E (if b then A_A else A_B) ρ
                (Real.sqrt (rodWaveCoeff E ρ) * ω * l)).map Neg.neg := by
        rw [List.map_map]
        refine List.map_congr_left fun b _ ↦ ?_
        simp [harg, canonicalConjugatedRod_add_pi]
      rw [hmap, list_prod_neg, List.length_map, List.length_reverse, List.length_genFibWord,
        ← neg_one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ), smul_pow, one_pow,
        smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul]

/-- **Full spectral periodicity in the canonical configuration**: shifting `ω` by
`2 π / (√(ρ / E) * l)` preserves `rodTraceSeq ... n ω` for all `m_fib, l_fib, n : ℕ` and
all `ω : ℝ`. -/
theorem rodTraceSeq_canonical_periodic (m_fib l_fib n : ℕ)
    {E A_A A_B ρ l : ℝ} (hE : 0 < E) (hA_A : 0 < A_A) (hA_B : 0 < A_B) (hρ : 0 < ρ)
    (hl : 0 < l) (ω : ℝ) :
    rodTraceSeq m_fib l_fib E A_A ρ l hE hA_A hρ E A_B ρ l hE hA_B hρ n
        (ω + 2 * Real.pi / (Real.sqrt (ρ / E) * l)) =
      rodTraceSeq m_fib l_fib E A_A ρ l hE hA_A hρ E A_B ρ l hE hA_B hρ n ω := by
  rw [show ω + 2 * Real.pi / (Real.sqrt (ρ / E) * l) =
      (ω + Real.pi / (Real.sqrt (ρ / E) * l)) + Real.pi / (Real.sqrt (ρ / E) * l) by ring]
  rw [rodTraceSeq_canonical_antiperiodic m_fib l_fib n hE hA_A hA_B hρ hl,
    rodTraceSeq_canonical_antiperiodic m_fib l_fib n hE hA_A hA_B hρ hl, ← mul_assoc, ← pow_add,
    ← two_mul, Even.neg_one_pow (even_two_mul _), one_mul]

/-- Canonical golden-mean trace `x_0(ω) = 2 cos(√(ρ / E) * ω * l)`. -/
theorem rodTraceSeq_canonical_zero
    {E A_A A_B ρ l : ℝ} (hE : 0 < E) (hA_A : 0 < A_A) (hA_B : 0 < A_B) (hρ : 0 < ρ)
    (ω : ℝ) :
    rodTraceSeq 1 1 E A_A ρ l hE hA_A hρ E A_B ρ l hE hA_B hρ 0 ω =
      2 * Real.cos (Real.sqrt (ρ / E) * ω * l) := by
  rw [rodTraceSeq_zero, rodElement_trace, rodWaveCoeff_def]

/-- Canonical golden-mean trace `x_1(ω) = 2 cos(√(ρ / E) * ω * l)`. -/
theorem rodTraceSeq_canonical_one
    {E A_A A_B ρ l : ℝ} (hE : 0 < E) (hA_A : 0 < A_A) (hA_B : 0 < A_B) (hρ : 0 < ρ)
    (ω : ℝ) :
    rodTraceSeq 1 1 E A_A ρ l hE hA_A hρ E A_B ρ l hE hA_B hρ 1 ω =
      2 * Real.cos (Real.sqrt (ρ / E) * ω * l) := by
  rw [rodTraceSeq_one, rodElement_trace, rodWaveCoeff_def]

/-- Canonical golden-mean trace at `n = 2`:
`x_2(ω) = 2 cos²(√(ρ / E) ω l) - (A_A / A_B + A_B / A_A) sin²(√(ρ / E) ω l)`. -/
theorem rodTraceSeq_canonical_two
    {E A_A A_B ρ l : ℝ} (hE : 0 < E) (hA_A : 0 < A_A) (hA_B : 0 < A_B) (hρ : 0 < ρ)
    (ω : ℝ) :
    rodTraceSeq 1 1 E A_A ρ l hE hA_A hρ E A_B ρ l hE hA_B hρ 2 ω =
      2 * Real.cos (Real.sqrt (ρ / E) * ω * l) ^ 2 -
        (A_A / A_B + A_B / A_A) * Real.sin (Real.sqrt (ρ / E) * ω * l) ^ 2 := by
  rw [rodTraceSeq_eq_trace_rodTransfer, rodTransfer_add_two, rodTransfer_zero, rodTransfer_one,
    pow_one, pow_one, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_fin_two]
  by_cases hω : ω = 0
  · subst hω
    rw [rodElement_zero, rodElement_zero]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · rw [rodElement_apply_ne_zero E A_B ρ l hE hA_B hρ hω,
      rodElement_apply_ne_zero E A_A ρ l hE hA_A hρ hω]
    have hq : Real.sqrt (ρ / E) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hρ hE)).ne'
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, rodWaveCoeff_def]
    field_simp [hE.ne', hA_A.ne', hA_B.ne', hq, hω]
    ring

/-- Sign-discrepancy witness in the canonical structured-rod configuration (`E = 3.3e9`,
`ρ = 1140`, `2 * A_A = A_B` with `A_B = 1.963e-3`, `l = 0.07`) at `ω = π / (2 √(ρ / E) l)`:
`rodTraceSeq 1 1 ... 2 ω = -5 / 2 < 0`, whereas replacing `-` by `+` before the sine-squared term
evaluates to `5 / 2 > 0`. -/
theorem erratum_rod_canonical_x2_sign :
    ∃ (E A_A A_B ρ l : ℝ) (hE : 0 < E) (hA_A : 0 < A_A) (hA_B : 0 < A_B) (hρ : 0 < ρ),
      E = 3.3e9 ∧ ρ = 1140 ∧ A_B = 1.963e-3 ∧ 2 * A_A = A_B ∧ l = 0.07 ∧
        let ω : ℝ := Real.pi / (2 * Real.sqrt (ρ / E) * l)
        let paperFormula : ℝ :=
          2 * Real.cos (Real.sqrt (ρ / E) * ω * l) ^ 2 +
            (A_A / A_B + A_B / A_A) * Real.sin (Real.sqrt (ρ / E) * ω * l) ^ 2
        rodTraceSeq 1 1 E A_A ρ l hE hA_A hρ E A_B ρ l hE hA_B hρ 2 ω = -(5 / 2 : ℝ) ∧
          paperFormula = (5 / 2 : ℝ) ∧
          rodTraceSeq 1 1 E A_A ρ l hE hA_A hρ E A_B ρ l hE hA_B hρ 2 ω < 0 ∧
          0 < paperFormula ∧
          rodTraceSeq 1 1 E A_A ρ l hE hA_A hρ E A_B ρ l hE hA_B hρ 2 ω ≠ paperFormula := by
  have hE : (0 : ℝ) < 3.3e9 := by norm_num
  have hA_A : (0 : ℝ) < 1.963e-3 / 2 := by norm_num
  have hA_B : (0 : ℝ) < 1.963e-3 := by norm_num
  have hρ : (0 : ℝ) < 1140 := by norm_num
  refine ⟨3.3e9, 1.963e-3 / 2, 1.963e-3, 1140, 0.07, hE, hA_A, hA_B, hρ,
    rfl, rfl, rfl, by norm_num, rfl, ?_⟩
  have hq : Real.sqrt ((1140 : ℝ) / 3.3e9) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have harg : Real.sqrt ((1140 : ℝ) / 3.3e9) *
      (Real.pi / (2 * Real.sqrt ((1140 : ℝ) / 3.3e9) * 0.07)) * 0.07 = Real.pi / 2 := by
    field_simp [hq]
  have hratio : (1.963e-3 / 2 : ℝ) / 1.963e-3 + 1.963e-3 / (1.963e-3 / 2) = 5 / 2 := by
    norm_num
  have htr := rodTraceSeq_canonical_two hE hA_A hA_B hρ
    (Real.pi / (2 * Real.sqrt ((1140 : ℝ) / 3.3e9) * 0.07)) (l := 0.07)
  rw [harg, Real.cos_pi_div_two, Real.sin_pi_div_two, hratio] at htr
  dsimp only
  rw [htr, harg, Real.cos_pi_div_two, Real.sin_pi_div_two, hratio]
  norm_num

end CanonicalConfiguration

end Papers.arxiv_2302_10063.StructuredRod
