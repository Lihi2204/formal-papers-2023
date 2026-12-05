/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "The quantum vortices
   dynamics: spatio-temporal scale hierarchy and origin of turbulence", arXiv:2309.01085,
   https://arxiv.org/abs/2309.01085, DOI: https://doi.org/10.1088/1402-4896/ad8d90. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SymmetricFock.CreationAnnihilation
public import PaperLib.Analysis.UnboundedOperator.HarmonicOscillator1D
public import Papers.arxiv_2309_01085.CylindricalModes

import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval

/-!
# Single-Vortex Quantum Hilbert Space, Oscillator Quadratures, and Physical Scales

Formalizes the single-vortex canonical quantization carrier, internal harmonic-oscillator
quadratures, physical spatio-temporal scales, and truncated Kelvin-mode Fock space for Section 4 of
S. V. Talalov, *The quantum vortices dynamics: spatio-temporal scale hierarchy and origin of
turbulence* (`arXiv:2309.01085`, `Talalov_oct24.tex`, lines 530–575
and 643–648), including a formal disproof and `1 / 2` repair for **Erratum 5** and **Footnote 3**.

## Main declarations

* `OscillatorSpace`, `oscillatorKet`, `orthonormal_oscillatorKet`, `oscillatorKet_ne_zero`,
  `norm_oscillatorKet`, `inner_oscillatorKet`, `harmonicOscillator1D_oscillatorKet`,
  `OscillatorCore`, `dense_oscillatorCore`, `oscCoreKet`, `oscillatorCoreBasis`, `oscAnnihil`,
  `oscCreate`, `inner_oscAnnihil_eq_inner_oscCreate`,
  `oscCoreKet_eq_inv_sqrt_factorial_smul_oscCreate_pow`,
  `oscAnnihil_mul_oscCreate_sub_oscCreate_mul_oscAnnihil`.
* `paperOscChi`, `paperOscVarpi`, `oscChi`, `oscVarpi`,
  `paperOscChi_sq_add_paperOscVarpi_sq_oscCoreKet_ne`, `inner_oscChi_eq`, `inner_oscVarpi_eq`,
  `oscChi_mul_oscVarpi_sub_oscVarpi_mul_oscChi`, `oscChi_sq_add_oscVarpi_sq_oscCoreKet`,
  `coe_oscChi_sq_add_oscVarpi_sq_eq_harmonicOscillator1D`.
* `vortexTimeScale`, `vortexEnergyScale`, `naturalVortexMass`, `quantumScaleSigma`,
  `quantumScaleSigma_vortexScales`, `sqrt_planck_div_vortexScale_eq_iff`,
  `quantumScaleSigma_vortexScales_eq_pipeRadius_iff`.
* `KelvinModeSpace`, `kelvinBasisVec`, `kelvinVacuum`, `kelvinAnnihilOp`, `kelvinCreateOp`,
  `kelvinQuantizedMode`, `InternalOscKelvinSpace`, `SingleVortexSpace`, `vortexPureState`,
  `inner_vortexPureState`, `norm_vortexPureState`, `dense_span_vortexPureState`,
  `orthonormal_vortexPureState`, `vortexPureState_cylindricalDirichletModeLp_ne_zero`,
  `vortexPureState_cylindricalNeumannModeLp_ne_zero`.

## Source correspondence

* `Talalov_oct24.tex`:
  - `\label{space_quant}` and mode quantization (lines 530–555): `OscillatorSpace`,
    `oscillatorKet`, `OscillatorCore`, `oscAnnihil`, `oscCreate`, `oscChi`, `oscVarpi`,
    `KelvinModeSpace`, `kelvinQuantizedMode`, `InternalOscKelvinSpace`, `SingleVortexSpace`,
    `vortexPureState`.
  - Physical scales and Footnote 3 (lines 556–563): `vortexTimeScale`, `vortexEnergyScale`,
    `naturalVortexMass`, `quantumScaleSigma`, `quantumScaleSigma_vortexScales_eq_pipeRadius_iff`.
  - `\label{for_Gamma1}` and quantized squared radius (lines 570–575, 643–648):
    `paperOscChi_sq_add_paperOscVarpi_sq_oscCoreKet_ne`, `oscChi_sq_add_oscVarpi_sq_oscCoreKet`.

## Formalization Notes

* **Erratum 5 (`Talalov_oct24.tex`, lines 551–552 vs `\label{for_Gamma1}` line 572 and line 645)**:
  `χ → σ_{ph} (b + b⁺) / √2` and `ϖ → σ_{ph} (b - b⁺) / (i √2)` give `2 σ_{ph}² (b⁺ b + 1 / 2)`
  (`paperOscChi_sq_add_paperOscVarpi_sq_oscCoreKet_ne`); replacing `1 / √2` by `1 / 2`
  (`oscChi`, `oscVarpi`) yields `χ̂² + ϖ̂² = σ_{ph}² (b⁺ b + 1 / 2)`.
* **Footnote 3 (`Talalov_oct24.tex`, line 556 vs lines 559 and 562)**:
  `σ_{ph} = √(ℏ / (t₀ ℰ₀)) = √(ℏ / (μ₀ v₀ R_f))` agrees with `√(ℏ / (μ₀ v₀ R₀))` on line 556 if
  and only if `R_f = R₀` (`quantumScaleSigma_vortexScales_eq_pipeRadius_iff`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2309_01085

open Filter MeasureTheory PaperLib Set Submodule TauCeti UniformSpace
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal TensorProduct Topology

/-! ## Part 1: Harmonic-Oscillator Space, Ladder Core, and Erratum 5 -/

section OscillatorSpace

/-- Hilbert space `\boldsymbol{H}_b = L²(ℝ; ℂ)` of the quantized internal vortex-radius harmonic
oscillator (`Talalov_oct24.tex`, line 536). -/
abbrev OscillatorSpace : Type := Lp ℂ 2 (volume : Measure ℝ)

/-- Orthonormal harmonic-oscillator number ket `|s⟩ ∈ OscillatorSpace` realized as the `s`-th
complex Hermite function in `L²(ℝ; ℂ)` (`Talalov_oct24.tex`, line 538). -/
def oscillatorKet (s : ℕ) : OscillatorSpace := hermiteFunctionLp ℂ s
lemma oscillatorKet_def (s : ℕ) : oscillatorKet s = hermiteFunctionLp ℂ s := rfl

/-- Orthonormality of the harmonic-oscillator kets `|s⟩` in `OscillatorSpace`. -/
theorem orthonormal_oscillatorKet : Orthonormal ℂ oscillatorKet := orthonormal_hermiteFunctionLp
/-- Every oscillator ket `|s⟩` is non-zero in `OscillatorSpace`. -/
theorem oscillatorKet_ne_zero (s : ℕ) : oscillatorKet s ≠ 0 := orthonormal_oscillatorKet.ne_zero s
/-- Distinct occupation numbers give distinct oscillator kets `|s⟩`. -/
theorem oscillatorKet_injective : Function.Injective oscillatorKet :=
  orthonormal_oscillatorKet.linearIndependent.injective
@[simp, grind =] theorem norm_oscillatorKet (s : ℕ) : ‖oscillatorKet s‖ = 1 :=
  orthonormal_oscillatorKet.norm_eq_one s
/-- Inner product `⟪|s⟩, |t⟩⟫_ℂ = δ_{s, t}` of oscillator kets in `OscillatorSpace`. -/
@[grind =] theorem inner_oscillatorKet (s t : ℕ) :
    ⟪oscillatorKet s, oscillatorKet t⟫_ℂ = if s = t then 1 else 0 := inner_hermiteFunctionLp s t
/-- Every oscillator ket `|s⟩` belongs to `TauCeti.harmonicOscillator1D.domain`. -/
theorem oscillatorKet_mem_harmonicOscillator1D_domain (s : ℕ) :
    oscillatorKet s ∈ harmonicOscillator1D.domain :=
  hermiteFunctionLp_mem_harmonicOscillator1D_domain s

/-- Eigenvalue equation `H_{1D} |s⟩ = (2s + 1) |s⟩` on `OscillatorSpace`. -/
@[simp, grind =] theorem harmonicOscillator1D_oscillatorKet (s : ℕ) :
    harmonicOscillator1D ⟨oscillatorKet s, oscillatorKet_mem_harmonicOscillator1D_domain s⟩ =
      ((2 * (s : ℝ) + 1 : ℝ) : ℂ) • oscillatorKet s := by
  simpa only [oscillatorKet_def] using harmonicOscillator1D_hermiteFunctionLp s

/-- Half-scaled spectral identity `(1 / 2) H_{1D} |s⟩ = (s + 1 / 2) |s⟩` matching `b⁺ b + 1 / 2`. -/
theorem half_smul_harmonicOscillator1D_oscillatorKet (s : ℕ) :
    (1 / 2 : ℝ) •
        harmonicOscillator1D ⟨oscillatorKet s, oscillatorKet_mem_harmonicOscillator1D_domain s⟩ =
      (((s : ℝ) + 1 / 2 : ℝ) : ℂ) • oscillatorKet s := by
  rw [harmonicOscillator1D_oscillatorKet, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  congr 1; simp only [RCLike.ofReal_eq_complex_ofReal]; push_cast; ring

/-! ### Dense finite-mode Hermite core and algebraic bosonic ladder operators -/

/-- Finite linear span of the Hermite kets `|s⟩` inside `OscillatorSpace`, serving as an invariant
dense algebraic core for the bosonic ladder and quadrature operators. -/
def OscillatorCore : Submodule ℂ OscillatorSpace := Submodule.span ℂ (Set.range oscillatorKet)
lemma oscillatorCore_def : OscillatorCore = Submodule.span ℂ (Set.range oscillatorKet) := rfl
/-- Membership of `oscillatorKet s` in `OscillatorCore`. -/
theorem oscillatorKet_mem_oscillatorCore (s : ℕ) : oscillatorKet s ∈ OscillatorCore :=
  Submodule.subset_span ⟨s, rfl⟩

/-- `OscillatorCore` is dense in `OscillatorSpace = L²(ℝ; ℂ)`. -/
theorem dense_oscillatorCore : Dense (OscillatorCore : Set OscillatorSpace) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, oscillatorCore_def]
  have hrange : Set.range oscillatorKet = Set.range (hermiteHilbertBasis ℂ) := by
    rw [coe_hermiteHilbertBasis]; rfl
  rw [hrange]; exact (hermiteHilbertBasis ℂ).dense_span

/-- Every vector in `OscillatorCore` lies in `harmonicOscillator1D.domain`. -/
theorem oscillatorCore_le_harmonicOscillator1D_domain :
    OscillatorCore ≤ harmonicOscillator1D.domain := by
  rw [oscillatorCore_def, Submodule.span_le]
  rintro _ ⟨s, rfl⟩; exact oscillatorKet_mem_harmonicOscillator1D_domain s

/-- Number ket `|s⟩` viewed as an element of the algebraic core `OscillatorCore`. -/
def oscCoreKet (s : ℕ) : OscillatorCore := ⟨oscillatorKet s, oscillatorKet_mem_oscillatorCore s⟩
lemma oscCoreKet_def (s : ℕ) :
    oscCoreKet s = ⟨oscillatorKet s, oscillatorKet_mem_oscillatorCore s⟩ := rfl
@[simp, grind =] theorem coe_oscCoreKet (s : ℕ) :
    (oscCoreKet s : OscillatorSpace) = oscillatorKet s := rfl
/-- Every core ket `oscCoreKet s` is non-zero in `OscillatorCore`. -/
theorem oscCoreKet_ne_zero (s : ℕ) : oscCoreKet s ≠ 0 :=
  fun h ↦ oscillatorKet_ne_zero s (congrArg Subtype.val h)
@[grind =] theorem norm_oscCoreKet (s : ℕ) : ‖oscCoreKet s‖ = 1 := norm_oscillatorKet s
/-- Inner product `⟪oscCoreKet s, oscCoreKet t⟫_ℂ = δ_{s, t}` on `OscillatorCore`. -/
@[grind =] theorem inner_oscCoreKet (s t : ℕ) :
    ⟪oscCoreKet s, oscCoreKet t⟫_ℂ = if s = t then 1 else 0 := inner_oscillatorKet s t

/-- Canonical `ℂ`-basis of `OscillatorCore` indexed by occupation number `s : ℕ`. -/
def oscillatorCoreBasis : Module.Basis ℕ ℂ OscillatorCore :=
  Module.Basis.span orthonormal_oscillatorKet.linearIndependent
@[simp, grind =] theorem oscillatorCoreBasis_apply (s : ℕ) :
    oscillatorCoreBasis s = oscCoreKet s :=
  Module.Basis.span_apply orthonormal_oscillatorKet.linearIndependent s

private lemma oscCore_eq_sum_repr (u : OscillatorCore) :
    u = ∑ i ∈ (oscillatorCoreBasis.repr u).support,
      oscillatorCoreBasis.repr u i • oscCoreKet i := by
  conv_lhs => rw [← oscillatorCoreBasis.linearCombination_repr u]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [oscillatorCoreBasis_apply]

/-- Coordinate of `u ∈ OscillatorCore` in `oscillatorCoreBasis` equals the Hermite Fourier
coefficient `(hermiteHilbertBasis ℂ).repr u s = ⟪|s⟩, u⟫_ℂ`. -/
theorem oscillatorCoreBasis_repr_apply (u : OscillatorCore) (s : ℕ) :
    oscillatorCoreBasis.repr u s = (hermiteHilbertBasis ℂ).repr (u : OscillatorSpace) s := by
  rw [hermiteHilbertBasis_repr_apply, ← oscillatorKet_def, ← coe_oscCoreKet]
  change oscillatorCoreBasis.repr u s = ⟪oscCoreKet s, u⟫_ℂ
  conv_rhs => rw [oscCore_eq_sum_repr u]
  rw [inner_sum]; simp only [inner_smul_right, inner_oscCoreKet, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ (oscillatorCoreBasis.repr u).support
  · rw [Finset.sum_eq_single s (fun b _ hb ↦ ite_eq_right (Ne.symm hb)) (fun h ↦ absurd hs h),
      ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun hsb : s = b ↦ hs (hsb ▸ hb)]
    exact Finsupp.notMem_support_iff.mp hs

/-- Bosonic annihilation operator `b̂ : OscillatorCore →ₗ[ℂ] OscillatorCore` acting on number kets
by `b̂ |0⟩ = 0` and `b̂ |s + 1⟩ = √(s + 1) |s⟩` (`Talalov_oct24.tex`, lines 538–539). -/
def oscAnnihil : OscillatorCore →ₗ[ℂ] OscillatorCore :=
  (Finsupp.linearCombination ℂ fun s : ℕ ↦
    match s with | 0 => 0 | n + 1 => ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • oscCoreKet n).comp
    oscillatorCoreBasis.repr.toLinearMap
lemma oscAnnihil_def :
    oscAnnihil = (Finsupp.linearCombination ℂ fun s : ℕ ↦
      match s with | 0 => 0 | n + 1 => ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • oscCoreKet n).comp
      oscillatorCoreBasis.repr.toLinearMap := rfl

/-- Bosonic creation operator `b̂⁺ : OscillatorCore →ₗ[ℂ] OscillatorCore` acting on number kets by
`b̂⁺ |s⟩ = √(s + 1) |s + 1⟩` (`Talalov_oct24.tex`, line 538). -/
def oscCreate : OscillatorCore →ₗ[ℂ] OscillatorCore :=
  (Finsupp.linearCombination ℂ fun s : ℕ ↦
    ((Real.sqrt ((s : ℝ) + 1) : ℝ) : ℂ) • oscCoreKet (s + 1)).comp
    oscillatorCoreBasis.repr.toLinearMap
lemma oscCreate_def :
    oscCreate = (Finsupp.linearCombination ℂ fun s : ℕ ↦
      ((Real.sqrt ((s : ℝ) + 1) : ℝ) : ℂ) • oscCoreKet (s + 1)).comp
      oscillatorCoreBasis.repr.toLinearMap := rfl

@[simp, grind =] theorem oscAnnihil_oscCoreKet_zero : oscAnnihil (oscCoreKet 0) = 0 := by
  rw [oscAnnihil_def, ← oscillatorCoreBasis_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Module.Basis.repr_self, Finsupp.linearCombination_single, one_smul]
@[simp, grind =] theorem oscAnnihil_oscCoreKet_succ (s : ℕ) :
    oscAnnihil (oscCoreKet (s + 1)) = ((Real.sqrt ((s : ℝ) + 1) : ℝ) : ℂ) • oscCoreKet s := by
  rw [oscAnnihil_def, ← oscillatorCoreBasis_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Module.Basis.repr_self, Finsupp.linearCombination_single, one_smul]
/-- Uniform basis action `b̂ |s⟩ = √s |s - 1⟩` for all `s : ℕ`. -/
theorem oscAnnihil_oscCoreKet (s : ℕ) :
    oscAnnihil (oscCoreKet s) = ((Real.sqrt (s : ℝ) : ℝ) : ℂ) • oscCoreKet (s - 1) := by
  cases s with
  | zero => simp
  | succ n => rw [oscAnnihil_oscCoreKet_succ, Nat.add_sub_cancel]; push_cast; rfl
@[simp, grind =] theorem oscCreate_oscCoreKet (s : ℕ) :
    oscCreate (oscCoreKet s) = ((Real.sqrt ((s : ℝ) + 1) : ℝ) : ℂ) • oscCoreKet (s + 1) := by
  rw [oscCreate_def, ← oscillatorCoreBasis_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Module.Basis.repr_self, Finsupp.linearCombination_single, one_smul]

/-- Iterated creation `(b̂⁺)^s |0⟩ = √(s!) |s⟩` on `OscillatorCore`. -/
theorem oscCreate_pow_oscCoreKet_zero (s : ℕ) :
    (oscCreate ^ s) (oscCoreKet 0) = ((Real.sqrt (s.factorial : ℝ) : ℝ) : ℂ) • oscCoreKet s := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, oscCreate_oscCoreKet, smul_smul,
      ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _), Nat.factorial_succ]
    push_cast; rw [mul_comm ((n : ℝ) + 1)]
/-- Vacuum generation identity `|s⟩ = (1 / √(s!)) (b̂⁺)^s |0⟩` on `OscillatorCore`. -/
theorem oscCoreKet_eq_inv_sqrt_factorial_smul_oscCreate_pow (s : ℕ) :
    oscCoreKet s =
      ((1 / Real.sqrt (s.factorial : ℝ) : ℝ) : ℂ) • (oscCreate ^ s) (oscCoreKet 0) := by
  rw [oscCreate_pow_oscCoreKet_zero, smul_smul, ← Complex.ofReal_mul,
    one_div_mul_cancel (Real.sqrt_pos.mpr (Nat.cast_pos.mpr s.factorial_pos)).ne',
    Complex.ofReal_one, one_smul]
/-- Vacuum generation identity `|s⟩ = (1 / √(s!)) (b̂⁺)^s |0⟩` coerced to `OscillatorSpace`. -/
theorem oscillatorKet_eq_inv_sqrt_factorial_smul_oscCreate_pow (s : ℕ) :
    oscillatorKet s = ((1 / Real.sqrt (s.factorial : ℝ) : ℝ) : ℂ) •
      (((oscCreate ^ s) (oscCoreKet 0) : OscillatorCore) : OscillatorSpace) := by
  simpa only [coe_oscCoreKet, Submodule.coe_smul] using
    congrArg (Subtype.val : OscillatorCore → OscillatorSpace)
      (oscCoreKet_eq_inv_sqrt_factorial_smul_oscCreate_pow s)

/-- Number operator action `(b̂⁺ b̂) |s⟩ = s • |s⟩` on `OscillatorCore`. -/
@[grind =] theorem oscCreate_mul_oscAnnihil_oscCoreKet (s : ℕ) :
    (oscCreate * oscAnnihil) (oscCoreKet s) = s • oscCoreKet s := by
  cases s with
  | zero => simp
  | succ n =>
    rw [mul_apply_eq_comp, oscAnnihil_oscCoreKet_succ, map_smul, oscCreate_oscCoreKet,
      smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), ← Nat.cast_one,
      ← Nat.cast_add, Complex.ofReal_natCast, Nat.cast_smul_eq_nsmul]
/-- Complex-scalar number operator action `(b̂⁺ b̂) |s⟩ = (s : ℂ) • |s⟩` on `OscillatorCore`. -/
theorem oscCreate_mul_oscAnnihil_oscCoreKet_cast (s : ℕ) :
    (oscCreate * oscAnnihil) (oscCoreKet s) = (s : ℂ) • oscCoreKet s := by
  rw [oscCreate_mul_oscAnnihil_oscCoreKet, Nat.cast_smul_eq_nsmul]

/-- Canonical commutation relation `[b̂, b̂⁺] = b̂ b̂⁺ - b̂⁺ b̂ = 1` on `OscillatorCore`
(`Talalov_oct24.tex`, line 539). -/
theorem oscAnnihil_mul_oscCreate_sub_oscCreate_mul_oscAnnihil :
    oscAnnihil * oscCreate - oscCreate * oscAnnihil = 1 := by
  refine oscillatorCoreBasis.ext fun s ↦ ?_
  rw [oscillatorCoreBasis_apply, LinearMap.sub_apply, one_apply_eq_self,
    oscCreate_mul_oscAnnihil_oscCoreKet_cast, mul_apply_eq_comp, oscCreate_oscCoreKet, map_smul,
    oscAnnihil_oscCoreKet_succ, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity), ← sub_smul]
  have h1 : (((s : ℝ) + 1 : ℝ) : ℂ) - (s : ℂ) = 1 := by push_cast; ring
  rw [h1, one_smul]

/-- Product identity `b̂ b̂⁺ = b̂⁺ b̂ + 1` in `OscillatorCore →ₗ[ℂ] OscillatorCore`. -/
theorem oscAnnihil_mul_oscCreate_eq_add_one :
    oscAnnihil * oscCreate = oscCreate * oscAnnihil + 1 :=
  (sub_eq_iff_eq_add.mp oscAnnihil_mul_oscCreate_sub_oscCreate_mul_oscAnnihil).trans (add_comm _ _)

/-- Formal adjointness `⟪b̂ u, v⟫_ℂ = ⟪u, b̂⁺ v⟫_ℂ` on `OscillatorCore`. -/
theorem inner_oscAnnihil_eq_inner_oscCreate (u v : OscillatorCore) :
    ⟪oscAnnihil u, v⟫_ℂ = ⟪u, oscCreate v⟫_ℂ := by
  conv_lhs => rw [oscCore_eq_sum_repr u, oscCore_eq_sum_repr v]
  conv_rhs => rw [oscCore_eq_sum_repr u, oscCore_eq_sum_repr v]
  rw [map_sum, map_sum, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
  congr 2
  cases i with
  | zero =>
    rw [oscAnnihil_oscCoreKet_zero, oscCreate_oscCoreKet, inner_zero_left, inner_smul_right,
      inner_oscCoreKet, ite_eq_right (Nat.zero_ne_add_one j), mul_zero]
  | succ n =>
    rw [oscAnnihil_oscCoreKet_succ, oscCreate_oscCoreKet, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, inner_oscCoreKet, inner_oscCoreKet]
    by_cases hnj : n = j
    · subst hnj; simp
    · rw [ite_eq_right hnj, ite_eq_right (fun h ↦ hnj (Nat.succ.inj h)), mul_zero, mul_zero]

/-- Symmetric adjointness `⟪b̂⁺ u, v⟫_ℂ = ⟪u, b̂ v⟫_ℂ` on `OscillatorCore`. -/
theorem inner_oscCreate_eq_inner_oscAnnihil (u v : OscillatorCore) :
    ⟪oscCreate u, v⟫_ℂ = ⟪u, oscAnnihil v⟫_ℂ := by
  rw [← inner_conj_symm (oscCreate u) v, ← inner_oscAnnihil_eq_inner_oscCreate v u, inner_conj_symm]

/-- Agreement of `b̂⁺ b̂ + 1 / 2` on `OscillatorCore` with `(1 / 2) • harmonicOscillator1D`. -/
theorem coe_oscCreate_mul_oscAnnihil_add_half_eq_harmonicOscillator1D (u : OscillatorCore) :
    (((oscCreate * oscAnnihil + ((1 / 2 : ℝ) : ℂ) • (1 : OscillatorCore →ₗ[ℂ] OscillatorCore)) u :
        OscillatorCore) : OscillatorSpace) =
      (1 / 2 : ℝ) • harmonicOscillator1D
        ⟨(u : OscillatorSpace), oscillatorCore_le_harmonicOscillator1D_domain u.2⟩ := by
  let L : OscillatorCore →ₗ[ℂ] OscillatorSpace := OscillatorCore.subtype.comp
    (oscCreate * oscAnnihil + ((1 / 2 : ℝ) : ℂ) • (1 : OscillatorCore →ₗ[ℂ] OscillatorCore))
  let R : OscillatorCore →ₗ[ℂ] OscillatorSpace := ((1 / 2 : ℝ) • harmonicOscillator1D.toFun).comp
    (Submodule.inclusion oscillatorCore_le_harmonicOscillator1D_domain)
  have hLR : L = R := oscillatorCoreBasis.ext fun s ↦ by
    rw [oscillatorCoreBasis_apply]; dsimp only [L, R]
    rw [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.add_apply, LinearMap.smul_apply,
      one_apply_eq_self, oscCreate_mul_oscAnnihil_oscCoreKet_cast, Submodule.coe_add,
      Submodule.coe_smul, Submodule.coe_smul, coe_oscCoreKet, ← add_smul, LinearMap.comp_apply,
      LinearMap.smul_apply]
    change ((s : ℂ) + ((1 / 2 : ℝ) : ℂ)) • oscillatorKet s = (1 / 2 : ℝ) • harmonicOscillator1D
      ⟨oscillatorKet s, oscillatorKet_mem_harmonicOscillator1D_domain s⟩
    rw [half_smul_harmonicOscillator1D_oscillatorKet]; congr 1; push_cast; ring
  exact DFunLike.congr_fun hLR u

/-! ### Erratum 5: paper's `1 / √2` quadratures vs repaired `1 / 2` quadratures -/

/-- The paper's `1 / √2`-normalized quadrature `χ̂_{paper}(σ) = (σ / √2) (b̂ + b̂⁺)` on
`OscillatorCore` (`Talalov_oct24.tex`, line 551). -/
def paperOscChi (σ : ℝ) : OscillatorCore →ₗ[ℂ] OscillatorCore :=
  (σ / Real.sqrt 2 : ℂ) • (oscAnnihil + oscCreate)
lemma paperOscChi_def (σ : ℝ) :
    paperOscChi σ = (σ / Real.sqrt 2 : ℂ) • (oscAnnihil + oscCreate) := rfl

/-- The paper's `1 / √2`-normalized conjugate quadrature `ϖ̂_{paper}(σ) = (σ / (i √2)) (b̂ - b̂⁺)`
on `OscillatorCore` (`Talalov_oct24.tex`, line 552). -/
def paperOscVarpi (σ : ℝ) : OscillatorCore →ₗ[ℂ] OscillatorCore :=
  ((σ / Real.sqrt 2 : ℂ) / Complex.I) • (oscAnnihil - oscCreate)
lemma paperOscVarpi_def (σ : ℝ) :
    paperOscVarpi σ = ((σ / Real.sqrt 2 : ℂ) / Complex.I) • (oscAnnihil - oscCreate) := rfl

private lemma quad_sum_sq_aux (c : ℂ) :
    (c • (oscAnnihil + oscCreate)) ^ 2 + ((c / Complex.I) • (oscAnnihil - oscCreate)) ^ 2 =
      (4 * c ^ 2) • (oscCreate * oscAnnihil +
        ((1 / 2 : ℝ) : ℂ) • (1 : OscillatorCore →ₗ[ℂ] OscillatorCore)) := by
  have hI : (c / Complex.I) ^ 2 = -(c ^ 2) := by rw [div_pow, Complex.I_sq, div_neg, div_one]
  rw [smul_pow, smul_pow, hI, neg_smul, ← sub_eq_add_neg, ← smul_sub]
  have hdiff : (oscAnnihil + oscCreate) ^ 2 - (oscAnnihil - oscCreate) ^ 2 = (4 : ℂ) •
      (oscCreate * oscAnnihil + ((1 / 2 : ℝ) : ℂ) • (1 : OscillatorCore →ₗ[ℂ] OscillatorCore)) := by
    rw [sq, sq, mul_add, add_mul, add_mul, mul_sub, sub_mul, sub_mul,
      oscAnnihil_mul_oscCreate_eq_add_one]
    module
  rw [hdiff, smul_smul, mul_comm]

private lemma quad_comm_aux (c : ℂ) :
    (c • (oscAnnihil + oscCreate)) * ((c / Complex.I) • (oscAnnihil - oscCreate)) -
        ((c / Complex.I) • (oscAnnihil - oscCreate)) * (c • (oscAnnihil + oscCreate)) =
      (2 * Complex.I * c ^ 2) • (1 : OscillatorCore →ₗ[ℂ] OscillatorCore) := by
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_smul, smul_smul, mul_comm (c / Complex.I) c, ← smul_sub]
  have hcomm : (oscAnnihil + oscCreate) * (oscAnnihil - oscCreate) -
      (oscAnnihil - oscCreate) * (oscAnnihil + oscCreate) =
      (-2 : ℂ) • (1 : OscillatorCore →ₗ[ℂ] OscillatorCore) := by
    rw [mul_sub, add_mul, add_mul, mul_add, sub_mul, sub_mul, oscAnnihil_mul_oscCreate_eq_add_one]
    module
  rw [hcomm, smul_smul]; congr 1; rw [div_eq_mul_inv, Complex.inv_I]; ring

/-- Operator sum-of-squares `paperOscChi σ ^ 2 + paperOscVarpi σ ^ 2 = 2 σ² (b̂⁺ b̂ + 1 / 2)`. -/
theorem paperOscChi_sq_add_paperOscVarpi_sq (σ : ℝ) :
    paperOscChi σ ^ 2 + paperOscVarpi σ ^ 2 = ((2 * σ ^ 2 : ℝ) : ℂ) •
      (oscCreate * oscAnnihil + ((1 / 2 : ℝ) : ℂ) • (1 : OscillatorCore →ₗ[ℂ] OscillatorCore)) := by
  rw [paperOscChi_def, paperOscVarpi_def, quad_sum_sq_aux]; congr 1
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)
  rw [div_pow, hsq2]; push_cast; ring

/-- **Erratum 5**: `(paperOscChi σ ^ 2 + paperOscVarpi σ ^ 2) |s⟩ = 2 σ² (s + 1 / 2) |s⟩`. -/
theorem paperOscChi_sq_add_paperOscVarpi_sq_oscCoreKet (σ : ℝ) (s : ℕ) :
    (paperOscChi σ ^ 2 + paperOscVarpi σ ^ 2) (oscCoreKet s) =
      ((2 * σ ^ 2 * ((s : ℝ) + 1 / 2) : ℝ) : ℂ) • oscCoreKet s := by
  rw [paperOscChi_sq_add_paperOscVarpi_sq, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, one_apply_eq_self, oscCreate_mul_oscAnnihil_oscCoreKet_cast,
    ← add_smul, smul_smul]
  congr 1; push_cast; ring

/-- **Erratum 5 disproof**: for `σ ≠ 0` and any `s : ℕ`, the paper's `1 / √2` quadratures do NOT
yield the eigenvalue `σ² (s + 1 / 2)` claimed in `\label{for_Gamma1}` and line 645. -/
theorem paperOscChi_sq_add_paperOscVarpi_sq_oscCoreKet_ne {σ : ℝ} (hσ : σ ≠ 0) (s : ℕ) :
    (paperOscChi σ ^ 2 + paperOscVarpi σ ^ 2) (oscCoreKet s) ≠
      ((σ ^ 2 * ((s : ℝ) + 1 / 2) : ℝ) : ℂ) • oscCoreKet s := by
  rw [paperOscChi_sq_add_paperOscVarpi_sq_oscCoreKet]; intro heq
  have hsub : (((2 * σ ^ 2 * ((s : ℝ) + 1 / 2) - σ ^ 2 * ((s : ℝ) + 1 / 2) : ℝ) : ℂ)) •
      oscCoreKet s = 0 := by rw [Complex.ofReal_sub, sub_smul, heq, sub_self]
  rcases smul_eq_zero.mp hsub with hsc | hket
  · linarith [Complex.ofReal_eq_zero.mp hsc,
      mul_pos (sq_pos_of_ne_zero hσ) (by positivity : (0 : ℝ) < (s : ℝ) + 1 / 2)]
  · exact oscCoreKet_ne_zero s hket

/-- Repaired `1 / 2`-normalized quadrature `χ̂(σ) = (σ / 2) (b̂ + b̂⁺)` on `OscillatorCore`
(`Erratum 5`, repairing `Talalov_oct24.tex`, line 551). -/
def oscChi (σ : ℝ) : OscillatorCore →ₗ[ℂ] OscillatorCore := (σ / 2 : ℂ) • (oscAnnihil + oscCreate)
lemma oscChi_def (σ : ℝ) : oscChi σ = (σ / 2 : ℂ) • (oscAnnihil + oscCreate) := rfl

/-- Repaired `1 / 2`-normalized conjugate quadrature `ϖ̂(σ) = (σ / (2 i)) (b̂ - b̂⁺)` on
`OscillatorCore` (`Erratum 5`, repairing `Talalov_oct24.tex`, line 552). -/
def oscVarpi (σ : ℝ) : OscillatorCore →ₗ[ℂ] OscillatorCore :=
  ((σ / 2 : ℂ) / Complex.I) • (oscAnnihil - oscCreate)
lemma oscVarpi_def (σ : ℝ) :
    oscVarpi σ = ((σ / 2 : ℂ) / Complex.I) • (oscAnnihil - oscCreate) := rfl

/-- Formal self-symmetry `⟪oscChi σ u, v⟫_ℂ = ⟪u, oscChi σ v⟫_ℂ` on `OscillatorCore`. -/
theorem inner_oscChi_eq (σ : ℝ) (u v : OscillatorCore) :
    ⟪oscChi σ u, v⟫_ℂ = ⟪u, oscChi σ v⟫_ℂ := by
  rw [oscChi_def, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.add_apply, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    inner_oscAnnihil_eq_inner_oscCreate, inner_oscCreate_eq_inner_oscAnnihil,
    map_div₀, Complex.conj_ofReal, map_ofNat, add_comm ⟪u, oscCreate v⟫_ℂ]
/-- Formal self-symmetry `⟪oscVarpi σ u, v⟫_ℂ = ⟪u, oscVarpi σ v⟫_ℂ` on `OscillatorCore`. -/
theorem inner_oscVarpi_eq (σ : ℝ) (u v : OscillatorCore) :
    ⟪oscVarpi σ u, v⟫_ℂ = ⟪u, oscVarpi σ v⟫_ℂ := by
  rw [oscVarpi_def, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.sub_apply, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    inner_oscAnnihil_eq_inner_oscCreate, inner_oscCreate_eq_inner_oscAnnihil,
    map_div₀, map_div₀, Complex.conj_ofReal, map_ofNat, Complex.conj_I, div_neg]
  ring
/-- Canonical commutator `[oscChi σ, oscVarpi σ] = i (σ² / 2) • 1` on `OscillatorCore`. -/
theorem oscChi_mul_oscVarpi_sub_oscVarpi_mul_oscChi (σ : ℝ) :
    oscChi σ * oscVarpi σ - oscVarpi σ * oscChi σ =
      (Complex.I * ((σ ^ 2 / 2 : ℝ) : ℂ)) • (1 : OscillatorCore →ₗ[ℂ] OscillatorCore) := by
  rw [oscChi_def, oscVarpi_def, quad_comm_aux]; congr 1; push_cast; ring
/-- Repaired operator sum-of-squares `oscChi σ ^ 2 + oscVarpi σ ^ 2 = σ² (b̂⁺ b̂ + 1 / 2)`. -/
theorem oscChi_sq_add_oscVarpi_sq (σ : ℝ) :
    oscChi σ ^ 2 + oscVarpi σ ^ 2 = ((σ ^ 2 : ℝ) : ℂ) •
      (oscCreate * oscAnnihil + ((1 / 2 : ℝ) : ℂ) • (1 : OscillatorCore →ₗ[ℂ] OscillatorCore)) := by
  rw [oscChi_def, oscVarpi_def, quad_sum_sq_aux]; congr 1; push_cast; ring
/-- Exact ket eigenvalue `(oscChi σ ^ 2 + oscVarpi σ ^ 2) |s⟩ = σ² (s + 1 / 2) |s⟩`. -/
@[grind =] theorem oscChi_sq_add_oscVarpi_sq_oscCoreKet (σ : ℝ) (s : ℕ) :
    (oscChi σ ^ 2 + oscVarpi σ ^ 2) (oscCoreKet s) =
      ((σ ^ 2 * ((s : ℝ) + 1 / 2) : ℝ) : ℂ) • oscCoreKet s := by
  rw [oscChi_sq_add_oscVarpi_sq, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, oscCreate_mul_oscAnnihil_oscCoreKet_cast, ← add_smul, smul_smul]
  congr 1; push_cast; ring

/-- Exact identification of `oscChi σ ^ 2 + oscVarpi σ ^ 2` on `OscillatorCore` with
`(σ² / 2) • harmonicOscillator1D` on `OscillatorSpace`. -/
theorem coe_oscChi_sq_add_oscVarpi_sq_eq_harmonicOscillator1D (σ : ℝ) (u : OscillatorCore) :
    (((oscChi σ ^ 2 + oscVarpi σ ^ 2) u : OscillatorCore) : OscillatorSpace) =
      (σ ^ 2 / 2 : ℝ) • harmonicOscillator1D
        ⟨(u : OscillatorSpace), oscillatorCore_le_harmonicOscillator1D_domain u.2⟩ := by
  rw [oscChi_sq_add_oscVarpi_sq, LinearMap.smul_apply, Submodule.coe_smul,
    coe_oscCreate_mul_oscAnnihil_add_half_eq_harmonicOscillator1D,
    RCLike.real_smul_eq_coe_smul (K := ℂ) (1 / 2 : ℝ),
    RCLike.real_smul_eq_coe_smul (K := ℂ) (σ ^ 2 / 2 : ℝ), smul_smul]
  congr 1; simp only [RCLike.ofReal_eq_complex_ofReal]; push_cast; ring

end OscillatorSpace

/-! ## Part 2: Physical Vortex Scale Constants and Footnote 3 -/

section PhysicalScales

/-- Classical vortex time scale `t₀ = R_f / v₀` (`Talalov_oct24.tex`, line 559). -/
def vortexTimeScale (Rf v₀ : ℝ) : ℝ := Rf / v₀
lemma vortexTimeScale_def (Rf v₀ : ℝ) : vortexTimeScale Rf v₀ = Rf / v₀ := rfl
/-- Classical vortex energy scale `ℰ₀ = μ₀ v₀²` (`Talalov_oct24.tex`, line 559). -/
def vortexEnergyScale (μ₀ v₀ : ℝ) : ℝ := μ₀ * v₀ ^ 2
lemma vortexEnergyScale_def (μ₀ v₀ : ℝ) : vortexEnergyScale μ₀ v₀ = μ₀ * v₀ ^ 2 := rfl
/-- Natural vortex mass parameter `μ̃₀ = ϱ₀ R_f³` (`Talalov_oct24.tex`, line 561). -/
def naturalVortexMass (ϱ₀ Rf : ℝ) : ℝ := ϱ₀ * Rf ^ 3
lemma naturalVortexMass_def (ϱ₀ Rf : ℝ) : naturalVortexMass ϱ₀ Rf = ϱ₀ * Rf ^ 3 := rfl
/-- Dimensionless quantum scale parameter `σ_{ph} = √(ℏ / (t₀ ℰ₀))` (`Talalov_oct24.tex`,
line 556). -/
def quantumScaleSigma (ℏ t₀ E₀ : ℝ) : ℝ := Real.sqrt (ℏ / (t₀ * E₀))
lemma quantumScaleSigma_def (ℏ t₀ E₀ : ℝ) :
    quantumScaleSigma ℏ t₀ E₀ = Real.sqrt (ℏ / (t₀ * E₀)) := rfl

/-- Strict positivity `0 < vortexTimeScale Rf v₀` when `0 < Rf` and `0 < v₀`. -/
theorem vortexTimeScale_pos {Rf v₀ : ℝ} (hRf : 0 < Rf) (hv₀ : 0 < v₀) :
    0 < vortexTimeScale Rf v₀ := div_pos hRf hv₀
/-- Strict positivity `0 < vortexEnergyScale μ₀ v₀` when `0 < μ₀` and `0 < v₀`. -/
theorem vortexEnergyScale_pos {μ₀ v₀ : ℝ} (hμ₀ : 0 < μ₀) (hv₀ : 0 < v₀) :
    0 < vortexEnergyScale μ₀ v₀ := by rw [vortexEnergyScale_def]; positivity
/-- Strict positivity `0 < naturalVortexMass ϱ₀ Rf` when `0 < ϱ₀` and `0 < Rf`. -/
theorem naturalVortexMass_pos {ϱ₀ Rf : ℝ} (hϱ₀ : 0 < ϱ₀) (hRf : 0 < Rf) :
    0 < naturalVortexMass ϱ₀ Rf := by rw [naturalVortexMass_def]; positivity
/-- Nonnegativity `0 ≤ quantumScaleSigma ℏ t₀ E₀` for all real arguments. -/
theorem quantumScaleSigma_nonneg (ℏ t₀ E₀ : ℝ) : 0 ≤ quantumScaleSigma ℏ t₀ E₀ := Real.sqrt_nonneg _
/-- Strict positivity `0 < quantumScaleSigma ℏ t₀ E₀` when `0 < ℏ`, `0 < t₀`, and `0 < E₀`. -/
theorem quantumScaleSigma_pos {ℏ t₀ E₀ : ℝ} (hℏ : 0 < ℏ) (ht₀ : 0 < t₀) (hE₀ : 0 < E₀) :
    0 < quantumScaleSigma ℏ t₀ E₀ := Real.sqrt_pos.mpr (div_pos hℏ (mul_pos ht₀ hE₀))
/-- Squared quantum scale `quantumScaleSigma ℏ t₀ E₀ ^ 2 = ℏ / (t₀ * E₀)` for nonnegative inputs. -/
theorem sq_quantumScaleSigma {ℏ t₀ E₀ : ℝ} (hℏ : 0 ≤ ℏ) (ht₀ : 0 ≤ t₀) (hE₀ : 0 ≤ E₀) :
    quantumScaleSigma ℏ t₀ E₀ ^ 2 = ℏ / (t₀ * E₀) :=
  Real.sq_sqrt (div_nonneg hℏ (mul_nonneg ht₀ hE₀))

/-- Classical action scale identity `t₀ ℰ₀ = μ₀ v₀ R_f` for `v₀ ≠ 0`. -/
theorem vortexTimeScale_mul_vortexEnergyScale (Rf μ₀ : ℝ) {v₀ : ℝ} (hv₀ : v₀ ≠ 0) :
    vortexTimeScale Rf v₀ * vortexEnergyScale μ₀ v₀ = μ₀ * v₀ * Rf := by
  rw [vortexTimeScale_def, vortexEnergyScale_def]; field_simp [hv₀]
/-- Substitution of `t₀ = R_f / v₀` and `ℰ₀ = μ₀ v₀²` into `σ_{ph}` yields `√(ℏ / (μ₀ v₀ R_f))`. -/
theorem quantumScaleSigma_vortexScales (ℏ Rf μ₀ : ℝ) {v₀ : ℝ} (hv₀ : v₀ ≠ 0) :
    quantumScaleSigma ℏ (vortexTimeScale Rf v₀) (vortexEnergyScale μ₀ v₀) =
      Real.sqrt (ℏ / (μ₀ * v₀ * Rf)) := by
  rw [quantumScaleSigma_def, vortexTimeScale_mul_vortexEnergyScale Rf μ₀ hv₀]
/-- **Footnote 3 (`Talalov_oct24.tex`, lines 556 and 562)**: for `0 < ℏ`, `0 < μ₀`, `0 < v₀`,
`0 < Rf`, and `0 < R₀`, `√(ℏ / (μ₀ v₀ Rf)) = √(ℏ / (μ₀ v₀ R₀))` holds if and only if `Rf = R₀`. -/
theorem sqrt_planck_div_vortexScale_eq_iff {ℏ μ₀ v₀ Rf R₀ : ℝ}
    (hℏ : 0 < ℏ) (hμ₀ : 0 < μ₀) (hv₀ : 0 < v₀) (hRf : 0 < Rf) (hR₀ : 0 < R₀) :
    Real.sqrt (ℏ / (μ₀ * v₀ * Rf)) = Real.sqrt (ℏ / (μ₀ * v₀ * R₀)) ↔ Rf = R₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hsq := congrArg (· ^ 2) h
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  have hmul := (div_eq_div_iff (by positivity) (by positivity)).mp hsq
  nlinarith [show 0 < ℏ * (μ₀ * v₀) by positivity]
/-- **Footnote 3 (`Talalov_oct24.tex`, line 556 vs line 562)**: for positive physical scales,
`quantumScaleSigma ℏ (vortexTimeScale Rf v₀) (vortexEnergyScale μ₀ v₀)` equals the pipe-radius
formula `√(ℏ / (μ₀ v₀ R₀))` if and only if `Rf = R₀`. -/
theorem quantumScaleSigma_vortexScales_eq_pipeRadius_iff {ℏ μ₀ v₀ Rf R₀ : ℝ}
    (hℏ : 0 < ℏ) (hμ₀ : 0 < μ₀) (hv₀ : 0 < v₀) (hRf : 0 < Rf) (hR₀ : 0 < R₀) :
    quantumScaleSigma ℏ (vortexTimeScale Rf v₀) (vortexEnergyScale μ₀ v₀) =
      Real.sqrt (ℏ / (μ₀ * v₀ * R₀)) ↔ Rf = R₀ := by
  rw [quantumScaleSigma_vortexScales ℏ Rf μ₀ hv₀.ne']
  exact sqrt_planck_div_vortexScale_eq_iff hℏ hμ₀ hv₀ hRf hR₀

end PhysicalScales

/-! ## Part 3: Kelvin-Mode Fock Space and Composite Single-Vortex Hilbert Space -/

section KelvinAndCompositeSpace

/-- Bosonic Fock space `\boldsymbol{H}_j = ℱ_s(ℂ^M)` of `M` active Kelvin-wave modes
(`Talalov_oct24.tex`, lines 541–548). -/
abbrev KelvinModeSpace (M : ℕ) : Type := SymmetricFock.SymFock (EuclideanSpace ℂ (Fin M))
/-- Canonical `m`-th single-mode basis vector in `EuclideanSpace ℂ (Fin M)`. -/
def kelvinBasisVec (M : ℕ) (m : Fin M) : EuclideanSpace ℂ (Fin M) := EuclideanSpace.single m 1
lemma kelvinBasisVec_def (M : ℕ) (m : Fin M) :
    kelvinBasisVec M m = EuclideanSpace.single m 1 := rfl
/-- Orthonormality of `(kelvinBasisVec M m)_{m : Fin M}` in `EuclideanSpace ℂ (Fin M)`. -/
theorem orthonormal_kelvinBasisVec (M : ℕ) : Orthonormal ℂ (kelvinBasisVec M) := by
  have heq : kelvinBasisVec M = ⇑(EuclideanSpace.basisFun (Fin M) ℂ) := by
    ext m i; rw [kelvinBasisVec_def, EuclideanSpace.basisFun_apply]
  rw [heq]; exact (EuclideanSpace.basisFun (Fin M) ℂ).orthonormal
@[simp, grind =] theorem norm_kelvinBasisVec (M : ℕ) (m : Fin M) : ‖kelvinBasisVec M m‖ = 1 :=
  (orthonormal_kelvinBasisVec M).norm_eq_one m
/-- Inner product `⟪kelvinBasisVec M m, kelvinBasisVec M n⟫_ℂ = δ_{m, n}`. -/
@[grind =] theorem inner_kelvinBasisVec (M : ℕ) (m n : Fin M) :
    ⟪kelvinBasisVec M m, kelvinBasisVec M n⟫_ℂ = if m = n then 1 else 0 :=
  orthonormal_iff_ite.mp (orthonormal_kelvinBasisVec M) m n

/-- Normalized Fock vacuum `|0⟩ ∈ KelvinModeSpace M` (`Talalov_oct24.tex`, line 548). -/
def kelvinVacuum (M : ℕ) : KelvinModeSpace M := SymmetricFock.vacuum
lemma kelvinVacuum_def (M : ℕ) : kelvinVacuum M = SymmetricFock.vacuum := rfl
@[simp, grind =] theorem norm_kelvinVacuum (M : ℕ) : ‖kelvinVacuum M‖ = 1 :=
  SymmetricFock.norm_vacuum
/-- Non-vanishing of the Kelvin Fock vacuum `|0⟩ ∈ KelvinModeSpace M`. -/
theorem kelvinVacuum_ne_zero (M : ℕ) : kelvinVacuum M ≠ 0 := SymmetricFock.vacuum_ne_zero

/-- Unbounded bosonic annihilation operator `â_m = a(e_m)` on `KelvinModeSpace M`. -/
def kelvinAnnihilOp (M : ℕ) (m : Fin M) : KelvinModeSpace M →ₗ.[ℂ] KelvinModeSpace M :=
  SymmetricFock.annihilOp (kelvinBasisVec M m)
lemma kelvinAnnihilOp_def (M : ℕ) (m : Fin M) :
    kelvinAnnihilOp M m = SymmetricFock.annihilOp (kelvinBasisVec M m) := rfl
@[simp, grind =] theorem kelvinAnnihilOp_domain (M : ℕ) (m : Fin M) :
    (kelvinAnnihilOp M m).domain =
      (SymmetricFock.numberOpSqrt (H := EuclideanSpace ℂ (Fin M))).domain := rfl
/-- Unbounded bosonic creation operator `â_m⁺ = a^*(e_m)` on `KelvinModeSpace M`. -/
def kelvinCreateOp (M : ℕ) (m : Fin M) : KelvinModeSpace M →ₗ.[ℂ] KelvinModeSpace M :=
  SymmetricFock.createOp (kelvinBasisVec M m)
lemma kelvinCreateOp_def (M : ℕ) (m : Fin M) :
    kelvinCreateOp M m = SymmetricFock.createOp (kelvinBasisVec M m) := rfl
@[simp, grind =] theorem kelvinCreateOp_domain (M : ℕ) (m : Fin M) :
    (kelvinCreateOp M m).domain =
      (SymmetricFock.numberOpSqrt (H := EuclideanSpace ℂ (Fin M))).domain := rfl
/-- Vacuum annihilation `â_m |0⟩ = 0` in `KelvinModeSpace M` (`Talalov_oct24.tex`, line 548). -/
@[simp, grind =] theorem kelvinAnnihilOp_vacuum (M : ℕ) (m : Fin M) :
    kelvinAnnihilOp M m ⟨kelvinVacuum M, SymmetricFock.vacuum_mem_numberOpSqrt_domain⟩ = 0 :=
  SymmetricFock.annihilOp_vacuum (kelvinBasisVec M m)
/-- Formal adjointness `⟪â_m Ψ, Φ⟫_ℂ = ⟪Ψ, â_m⁺ Φ⟫_ℂ` on `numberOpSqrt.domain`. -/
theorem inner_kelvinAnnihilOp_eq_inner_kelvinCreateOp (M : ℕ) (m : Fin M)
    (Ψ Φ : (SymmetricFock.numberOpSqrt (H := EuclideanSpace ℂ (Fin M))).domain) :
    ⟪kelvinAnnihilOp M m Ψ, (Φ : KelvinModeSpace M)⟫_ℂ =
      ⟪(Ψ : KelvinModeSpace M), kelvinCreateOp M m Φ⟫_ℂ :=
  SymmetricFock.inner_annihilOp_eq_inner_createOp (kelvinBasisVec M m) Ψ Φ
/-- Canonical commutation relation `[â_m, â_n⁺] Ψ = δ_{m, n} • Ψ` on `numberOp.domain`. -/
theorem kelvinAnnihilOp_createOp_sub_createOp_annihilOp (M : ℕ) (m n : Fin M)
    {Ψ : KelvinModeSpace M}
    (hΨ : Ψ ∈ (SymmetricFock.numberOp (H := EuclideanSpace ℂ (Fin M))).domain) :
    kelvinAnnihilOp M m
        ⟨kelvinCreateOp M n ⟨Ψ, SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
          SymmetricFock.createOp_mem_numberOpSqrt_domain (kelvinBasisVec M n) hΨ⟩ -
      kelvinCreateOp M n
        ⟨kelvinAnnihilOp M m ⟨Ψ, SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
          SymmetricFock.annihilOp_mem_numberOpSqrt_domain (kelvinBasisVec M m) hΨ⟩ =
      (if m = n then (1 : ℂ) else 0) • Ψ :=
  (SymmetricFock.annihilOp_createOp_sub_createOp_annihilOp
    (kelvinBasisVec M m) (kelvinBasisVec M n) hΨ).trans (by rw [inner_kelvinBasisVec])

/-- Quantized Kelvin-wave amplitude operator `𝔧̂_{-n} = σ_{ph} â_n` on `KelvinModeSpace M`. -/
def kelvinQuantizedMode (σ : ℝ) (M : ℕ) (m : Fin M) :
    KelvinModeSpace M →ₗ.[ℂ] KelvinModeSpace M :=
  (σ : ℂ) • SymmetricFock.annihilOp (kelvinBasisVec M m)
lemma kelvinQuantizedMode_def (σ : ℝ) (M : ℕ) (m : Fin M) :
    kelvinQuantizedMode σ M m = (σ : ℂ) • SymmetricFock.annihilOp (kelvinBasisVec M m) := rfl
@[simp, grind =] theorem kelvinQuantizedMode_domain (σ : ℝ) (M : ℕ) (m : Fin M) :
    (kelvinQuantizedMode σ M m).domain =
      (SymmetricFock.numberOpSqrt (H := EuclideanSpace ℂ (Fin M))).domain := rfl
@[simp, grind =] theorem kelvinQuantizedMode_apply (σ : ℝ) (M : ℕ) (m : Fin M)
    (Ψ : (SymmetricFock.numberOpSqrt (H := EuclideanSpace ℂ (Fin M))).domain) :
    kelvinQuantizedMode σ M m Ψ = (σ : ℂ) • kelvinAnnihilOp M m Ψ := rfl
@[grind =] theorem kelvinQuantizedMode_vacuum (σ : ℝ) (M : ℕ) (m : Fin M) :
    kelvinQuantizedMode σ M m
        ⟨kelvinVacuum M, SymmetricFock.vacuum_mem_numberOpSqrt_domain⟩ = 0 := by
  change (σ : ℂ) • kelvinAnnihilOp M m
    ⟨kelvinVacuum M, SymmetricFock.vacuum_mem_numberOpSqrt_domain⟩ = 0
  rw [kelvinAnnihilOp_vacuum, smul_zero]
/-- Coherent-vector eigenvalue equation `𝔧̂_{-m} |exp(v)⟩ = (σ v_m) |exp(v)⟩`. -/
@[grind =] theorem kelvinQuantizedMode_expVec (σ : ℝ) (M : ℕ) (m : Fin M)
    (v : EuclideanSpace ℂ (Fin M)) :
    kelvinQuantizedMode σ M m ⟨SymmetricFock.expVec v,
        SymmetricFock.expVec_mem_numberOpSqrt_domain v⟩ =
      ((σ : ℂ) * v m) • SymmetricFock.expVec v := by
  change (σ : ℂ) • SymmetricFock.annihilOp (kelvinBasisVec M m)
    ⟨SymmetricFock.expVec v, SymmetricFock.expVec_mem_numberOpSqrt_domain v⟩ = _
  rw [SymmetricFock.annihilOp_expVec, smul_smul]
  have hm : kelvinBasisVec M m = EuclideanSpace.basisFun (Fin M) ℂ m := by
    rw [kelvinBasisVec_def, EuclideanSpace.basisFun_apply]
  rw [hm, EuclideanSpace.basisFun_inner]

/-! ### Completed Hilbert tensor product `H₁ = H_{pq} ⊗̂ H_b ⊗̂ H_j` -/

/-- Completed internal Hilbert tensor product `\boldsymbol{H}_b \hat{\otimes} \boldsymbol{H}_j` of
the radial harmonic oscillator space and `M`-mode Kelvin Fock space. -/
def InternalOscKelvinSpace (M : ℕ) : Type :=
  UniformSpace.Completion (OscillatorSpace ⊗[ℂ] KelvinModeSpace M)

/-- Normed additive commutative group structure on `InternalOscKelvinSpace M`. -/
instance instNormedAddCommGroupInternalOscKelvinSpace (M : ℕ) :
    NormedAddCommGroup (InternalOscKelvinSpace M) :=
  inferInstanceAs (NormedAddCommGroup (Completion (OscillatorSpace ⊗[ℂ] KelvinModeSpace M)))
/-- Complex inner product space structure on `InternalOscKelvinSpace M`. -/
instance instInnerProductSpaceInternalOscKelvinSpace (M : ℕ) :
    InnerProductSpace ℂ (InternalOscKelvinSpace M) :=
  inferInstanceAs (InnerProductSpace ℂ (Completion (OscillatorSpace ⊗[ℂ] KelvinModeSpace M)))
/-- Completeness of `InternalOscKelvinSpace M`. -/
instance instCompleteSpaceInternalOscKelvinSpace (M : ℕ) :
    CompleteSpace (InternalOscKelvinSpace M) :=
  inferInstanceAs (CompleteSpace (Completion (OscillatorSpace ⊗[ℂ] KelvinModeSpace M)))

/-- Composite single-vortex Hilbert space
`\boldsymbol{H}_1 = \boldsymbol{H}_{pq} \hat{\otimes}
(\boldsymbol{H}_b \hat{\otimes} \boldsymbol{H}_j)` (`\label{space_quant}`, `Talalov_oct24.tex`,
line 534), polymorphic in `Hpq` so it instantiates uniformly to both `FreePositionSpace`
(line 536) and `PositionSpace R₀ R₁` (line 584). -/
def SingleVortexSpace (Hpq : Type*) [NormedAddCommGroup Hpq] [InnerProductSpace ℂ Hpq]
    (M : ℕ) : Type _ :=
  UniformSpace.Completion (Hpq ⊗[ℂ] InternalOscKelvinSpace M)

/-- Normed additive commutative group structure on `SingleVortexSpace Hpq M`. -/
instance instNormedAddCommGroupSingleVortexSpace (Hpq : Type*) [NormedAddCommGroup Hpq]
    [InnerProductSpace ℂ Hpq] (M : ℕ) : NormedAddCommGroup (SingleVortexSpace Hpq M) :=
  inferInstanceAs (NormedAddCommGroup (Completion (Hpq ⊗[ℂ] InternalOscKelvinSpace M)))
/-- Complex inner product space structure on `SingleVortexSpace Hpq M`. -/
instance instInnerProductSpaceSingleVortexSpace (Hpq : Type*) [NormedAddCommGroup Hpq]
    [InnerProductSpace ℂ Hpq] (M : ℕ) : InnerProductSpace ℂ (SingleVortexSpace Hpq M) :=
  inferInstanceAs (InnerProductSpace ℂ (Completion (Hpq ⊗[ℂ] InternalOscKelvinSpace M)))
/-- Completeness of `SingleVortexSpace Hpq M`. -/
instance instCompleteSpaceSingleVortexSpace (Hpq : Type*) [NormedAddCommGroup Hpq]
    [InnerProductSpace ℂ Hpq] (M : ℕ) : CompleteSpace (SingleVortexSpace Hpq M) :=
  inferInstanceAs (CompleteSpace (Completion (Hpq ⊗[ℂ] InternalOscKelvinSpace M)))

/-- Canonical dense `ℂ`-linear isometric embedding into `InternalOscKelvinSpace M`. -/
def internalCompletionIncl (M : ℕ) :
    (OscillatorSpace ⊗[ℂ] KelvinModeSpace M) →ₗᵢ[ℂ] InternalOscKelvinSpace M :=
  show (OscillatorSpace ⊗[ℂ] KelvinModeSpace M) →ₗᵢ[ℂ]
    Completion (OscillatorSpace ⊗[ℂ] KelvinModeSpace M) from Completion.toComplₗᵢ
/-- Canonical dense `ℂ`-linear isometric embedding into `SingleVortexSpace Hpq M`. -/
def singleVortexCompletionIncl (Hpq : Type*) [NormedAddCommGroup Hpq] [InnerProductSpace ℂ Hpq]
    (M : ℕ) : (Hpq ⊗[ℂ] InternalOscKelvinSpace M) →ₗᵢ[ℂ] SingleVortexSpace Hpq M :=
  show (Hpq ⊗[ℂ] InternalOscKelvinSpace M) →ₗᵢ[ℂ]
    Completion (Hpq ⊗[ℂ] InternalOscKelvinSpace M) from Completion.toComplₗᵢ
/-- `internalCompletionIncl M` has dense range in `InternalOscKelvinSpace M`. -/
theorem denseRange_internalCompletionIncl (M : ℕ) : DenseRange (internalCompletionIncl M) :=
  show DenseRange (Completion.toComplₗᵢ : (OscillatorSpace ⊗[ℂ] KelvinModeSpace M) →ₗᵢ[ℂ]
    Completion (OscillatorSpace ⊗[ℂ] KelvinModeSpace M)) from Completion.denseRange_coe
/-- `singleVortexCompletionIncl Hpq M` has dense range in `SingleVortexSpace Hpq M`. -/
theorem denseRange_singleVortexCompletionIncl (Hpq : Type*) [NormedAddCommGroup Hpq]
    [InnerProductSpace ℂ Hpq] (M : ℕ) : DenseRange (singleVortexCompletionIncl Hpq M) :=
  show DenseRange (Completion.toComplₗᵢ : (Hpq ⊗[ℂ] InternalOscKelvinSpace M) →ₗᵢ[ℂ]
    Completion (Hpq ⊗[ℂ] InternalOscKelvinSpace M)) from Completion.denseRange_coe

section PureStates

variable {Hpq : Type*} [NormedAddCommGroup Hpq] [InnerProductSpace ℂ Hpq] {M : ℕ}

/-- Pure factorized internal vector `φ ⊗̂ η ∈ InternalOscKelvinSpace M`. -/
def internalPureState (φ : OscillatorSpace) (η : KelvinModeSpace M) : InternalOscKelvinSpace M :=
  internalCompletionIncl M (φ ⊗ₜ[ℂ] η)
lemma internalPureState_def (φ : OscillatorSpace) (η : KelvinModeSpace M) :
    internalPureState φ η = internalCompletionIncl M (φ ⊗ₜ[ℂ] η) := rfl
@[simp, grind =] theorem inner_internalPureState (φ₁ φ₂ : OscillatorSpace)
    (η₁ η₂ : KelvinModeSpace M) :
    ⟪internalPureState φ₁ η₁, internalPureState φ₂ η₂⟫_ℂ = ⟪φ₁, φ₂⟫_ℂ * ⟪η₁, η₂⟫_ℂ := by
  rw [internalPureState_def, internalPureState_def, LinearIsometry.inner_map_map,
    TensorProduct.inner_tmul]
@[simp, grind =] theorem norm_internalPureState (φ : OscillatorSpace) (η : KelvinModeSpace M) :
    ‖internalPureState φ η‖ = ‖φ‖ * ‖η‖ := by
  rw [internalPureState_def, LinearIsometry.norm_map, TensorProduct.norm_tmul]

/-- Pure factorized three-sector state `ψ ⊗̂ φ ⊗̂ η ∈ SingleVortexSpace Hpq M`
(`\label{space_quant}`, `Talalov_oct24.tex`, line 534). -/
def vortexPureState (ψ : Hpq) (φ : OscillatorSpace) (η : KelvinModeSpace M) :
    SingleVortexSpace Hpq M :=
  singleVortexCompletionIncl Hpq M (ψ ⊗ₜ[ℂ] internalCompletionIncl M (φ ⊗ₜ[ℂ] η))
lemma vortexPureState_def (ψ : Hpq) (φ : OscillatorSpace) (η : KelvinModeSpace M) :
    vortexPureState ψ φ η =
      singleVortexCompletionIncl Hpq M (ψ ⊗ₜ[ℂ] internalCompletionIncl M (φ ⊗ₜ[ℂ] η)) := rfl
@[simp, grind =] theorem inner_vortexPureState (ψ₁ ψ₂ : Hpq) (φ₁ φ₂ : OscillatorSpace)
    (η₁ η₂ : KelvinModeSpace M) :
    ⟪vortexPureState ψ₁ φ₁ η₁, vortexPureState ψ₂ φ₂ η₂⟫_ℂ =
      ⟪ψ₁, ψ₂⟫_ℂ * ⟪φ₁, φ₂⟫_ℂ * ⟪η₁, η₂⟫_ℂ := by
  rw [vortexPureState_def, vortexPureState_def, LinearIsometry.inner_map_map,
    TensorProduct.inner_tmul, LinearIsometry.inner_map_map, TensorProduct.inner_tmul, mul_assoc]
@[simp, grind =] theorem norm_vortexPureState (ψ : Hpq) (φ : OscillatorSpace)
    (η : KelvinModeSpace M) : ‖vortexPureState ψ φ η‖ = ‖ψ‖ * ‖φ‖ * ‖η‖ := by
  rw [vortexPureState_def, LinearIsometry.norm_map, TensorProduct.norm_tmul,
    LinearIsometry.norm_map, TensorProduct.norm_tmul, mul_assoc]
@[simp, grind =] theorem vortexPureState_zero_left (φ : OscillatorSpace) (η : KelvinModeSpace M) :
    vortexPureState (0 : Hpq) φ η = 0 := by
  rw [vortexPureState_def, TensorProduct.zero_tmul, map_zero]
@[simp, grind =] theorem vortexPureState_zero_mid (ψ : Hpq) (η : KelvinModeSpace M) :
    vortexPureState ψ (0 : OscillatorSpace) η = 0 := by
  rw [vortexPureState_def, TensorProduct.zero_tmul, map_zero, TensorProduct.tmul_zero, map_zero]
@[simp, grind =] theorem vortexPureState_zero_right (ψ : Hpq) (φ : OscillatorSpace) :
    vortexPureState ψ φ (0 : KelvinModeSpace M) = 0 := by
  rw [vortexPureState_def, TensorProduct.tmul_zero, map_zero, TensorProduct.tmul_zero, map_zero]
theorem vortexPureState_smul_left (c : ℂ) (ψ : Hpq) (φ : OscillatorSpace) (η : KelvinModeSpace M) :
    vortexPureState (c • ψ) φ η = c • vortexPureState ψ φ η := by
  rw [vortexPureState_def, vortexPureState_def, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    map_smul]
theorem vortexPureState_smul_mid (c : ℂ) (ψ : Hpq) (φ : OscillatorSpace) (η : KelvinModeSpace M) :
    vortexPureState ψ (c • φ) η = c • vortexPureState ψ φ η := by
  rw [vortexPureState_def, vortexPureState_def, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    map_smul, TensorProduct.tmul_smul, map_smul]
theorem vortexPureState_smul_right (c : ℂ) (ψ : Hpq) (φ : OscillatorSpace)
    (η : KelvinModeSpace M) : vortexPureState ψ φ (c • η) = c • vortexPureState ψ φ η := by
  rw [vortexPureState_def, vortexPureState_def, TensorProduct.tmul_smul, map_smul,
    TensorProduct.tmul_smul, map_smul]
/-- Characterization of non-zero pure product states in `SingleVortexSpace Hpq M`. -/
theorem vortexPureState_ne_zero_iff {ψ : Hpq} {φ : OscillatorSpace} {η : KelvinModeSpace M} :
    vortexPureState ψ φ η ≠ 0 ↔ ψ ≠ 0 ∧ φ ≠ 0 ∧ η ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_vortexPureState, mul_ne_zero_iff, mul_ne_zero_iff,
    norm_ne_zero_iff, norm_ne_zero_iff, norm_ne_zero_iff, and_assoc]

/-- Finite linear combinations of factorized pure states `vortexPureState ψ φ η` are dense in
`SingleVortexSpace Hpq M`. -/
theorem dense_span_vortexPureState :
    Dense ((Submodule.span ℂ {Ψ : SingleVortexSpace Hpq M |
      ∃ (ψ : Hpq) (φ : OscillatorSpace) (η : KelvinModeSpace M),
        Ψ = vortexPureState ψ φ η} : Submodule ℂ (SingleVortexSpace Hpq M)) :
      Set (SingleVortexSpace Hpq M)) := by
  let S : Submodule ℂ (SingleVortexSpace Hpq M) :=
    Submodule.span ℂ {Ψ | ∃ ψ φ η, Ψ = vortexPureState ψ φ η}
  let Si : Submodule ℂ (InternalOscKelvinSpace M) :=
    Submodule.span ℂ {w | ∃ φ η, w = internalPureState φ η}
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  have hint : Dense (Si : Set (InternalOscKelvinSpace M)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
    intro w _
    refine (denseRange_internalCompletionIncl M).induction_on w Si.isClosed_topologicalClosure
      fun t ↦ Si.le_topologicalClosure <| TensorProduct.inductionOn t
        (fun φ η ↦ (Submodule.subset_span ⟨φ, η, rfl⟩ : internalPureState φ η ∈ Si))
        fun a b ha hb ↦ by rw [map_add]; exact Si.add_mem ha hb
  have htmul : ∀ (ψ : Hpq) (w : InternalOscKelvinSpace M),
      singleVortexCompletionIncl Hpq M (ψ ⊗ₜ[ℂ] w) ∈ S.topologicalClosure := fun ψ w ↦ by
    let f : InternalOscKelvinSpace M → SingleVortexSpace Hpq M :=
      fun x ↦ singleVortexCompletionIncl Hpq M (ψ ⊗ₜ[ℂ] x)
    have hf_lip : LipschitzWith (Real.toNNReal ‖ψ‖) f :=
      LipschitzWith.of_dist_le_mul fun u v ↦ by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (norm_nonneg ψ)]
        have hsub : f u - f v = singleVortexCompletionIncl Hpq M (ψ ⊗ₜ[ℂ] (u - v)) := by
          dsimp only [f]; rw [← map_sub, TensorProduct.tmul_sub]
        rw [hsub, LinearIsometry.norm_map, TensorProduct.norm_tmul]
    have hsub_S : (Si : Set (InternalOscKelvinSpace M)) ⊆ f ⁻¹' (S.topologicalClosure : Set _) :=
      fun v hv ↦ S.le_topologicalClosure <| by
        refine Submodule.span_induction (p := fun v _ ↦ f v ∈ S) ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨φ, η, rfl⟩
          exact (Submodule.subset_span ⟨ψ, φ, η, rfl⟩ : vortexPureState ψ φ η ∈ S)
        · dsimp only [f]; rw [TensorProduct.tmul_zero, map_zero]; exact S.zero_mem
        · intro a b _ _ ha hb
          dsimp only [f] at ha hb ⊢; rw [TensorProduct.tmul_add, map_add]; exact S.add_mem ha hb
        · intro c a _ ha
          dsimp only [f] at ha ⊢; rw [TensorProduct.tmul_smul, map_smul]; exact S.smul_mem c ha
    exact closure_minimal hsub_S (S.isClosed_topologicalClosure.preimage hf_lip.continuous) (hint w)
  intro Ψ _
  refine (denseRange_singleVortexCompletionIncl Hpq M).induction_on Ψ S.isClosed_topologicalClosure
    fun u ↦ TensorProduct.inductionOn u htmul fun a b ha hb ↦ by
      rw [map_add]; exact S.topologicalClosure.add_mem ha hb

/-- Tensor products of orthonormal families in `Hpq`, `OscillatorSpace`, and `KelvinModeSpace M`
form an orthonormal family in `SingleVortexSpace Hpq M`. -/
theorem orthonormal_vortexPureState {ι₁ ι₂ ι₃ : Type*} {e₁ : ι₁ → Hpq}
    {e₂ : ι₂ → OscillatorSpace} {e₃ : ι₃ → KelvinModeSpace M}
    (he₁ : Orthonormal ℂ e₁) (he₂ : Orthonormal ℂ e₂) (he₃ : Orthonormal ℂ e₃) :
    Orthonormal ℂ (fun p : ι₁ × ι₂ × ι₃ ↦ vortexPureState (e₁ p.1) (e₂ p.2.1) (e₃ p.2.2)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
  rw [inner_vortexPureState, orthonormal_iff_ite.mp he₁, orthonormal_iff_ite.mp he₂,
    orthonormal_iff_ite.mp he₃]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> by_cases h3 : i₃ = j₃ <;>
    simp [Prod.mk.injEq, h1, h2, h3]

end PureStates

/-! ### Non-vacuity witnesses on the confined cylindrical position space `PositionSpace R₀ R₁` -/

/-- Non-vanishing of the composite Dirichlet Bessel–Fourier single-vortex state in
`SingleVortexSpace (PositionSpace R₀ R₁) M` for `0 < R₀`, `0 < R₁`, `1 ≤ m`, and `1 ≤ k`. -/
theorem vortexPureState_cylindricalDirichletModeLp_ne_zero {R₀ R₁ : ℝ} {m ℓ k : ℕ}
    (s M : ℕ) (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    vortexPureState (cylindricalDirichletModeLp R₀ R₁ m ℓ k) (oscillatorKet s)
      (kelvinVacuum M) ≠ 0 :=
  vortexPureState_ne_zero_iff.mpr
    ⟨cylindricalDirichletModeLp_ne_zero hR₀ hR₁ hm hk, oscillatorKet_ne_zero s,
      kelvinVacuum_ne_zero M⟩

/-- Non-vanishing of the composite Neumann Bessel–Fourier single-vortex state in
`SingleVortexSpace (PositionSpace R₀ R₁) M` for `0 < R₀`, `0 < R₁`, `1 ≤ k`, and any `m : ℕ`. -/
theorem vortexPureState_cylindricalNeumannModeLp_ne_zero {R₀ R₁ : ℝ} (m : ℕ) {ℓ k : ℕ}
    (s M : ℕ) (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hk : 1 ≤ k) :
    vortexPureState (cylindricalNeumannModeLp R₀ R₁ m ℓ k) (oscillatorKet s)
      (kelvinVacuum M) ≠ 0 :=
  vortexPureState_ne_zero_iff.mpr
    ⟨cylindricalNeumannModeLp_ne_zero m hR₀ hR₁ hk, oscillatorKet_ne_zero s,
      kelvinVacuum_ne_zero M⟩

end KelvinAndCompositeSpace
end Papers.arxiv_2309_01085
end
