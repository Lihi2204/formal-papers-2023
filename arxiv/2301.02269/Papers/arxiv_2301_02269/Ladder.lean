module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Burgarth, Paolo Facchi, Robin
   Hillier, Marilena Ligabò, "Taming the Rotating Wave Approximation", arXiv:2301.02269 (v1),
   https://arxiv.org/abs/2301.02269v1, DOI: https://doi.org/10.22331/q-2024-02-21-1262. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Lp
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz

import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Operator
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval

/-!
# Complex Hermite Functions and Bosonic Ladder Operators on Schwartz Space

This module develops the one-dimensional bosonic Fock-space ladder calculus on the complex Schwartz
space `𝓢(ℝ, ℂ)` and its embedding into `L²(ℝ; ℂ)` (`Lp ℂ 2 volume`), under standard Lean axioms.
It provides complex Hermite Schwartz functions, the creation, annihilation, and number operators,
the canonical commutation relation `[a, a†] = I`, formal adjointness on `L²(ℝ; ℂ)`, and
number-operator Parseval identities.

## Main declarations

- **Complex Hermite functions & `L²(ℝ; ℂ)` embedding**:
  - `Papers.arxiv_2301_02269.hermiteSchwartzC`, `Papers.arxiv_2301_02269.hermiteSchwartzC_def`,
    `Papers.arxiv_2301_02269.hermiteSchwartzC_apply`
  - `Papers.arxiv_2301_02269.toL2CLM`, `Papers.arxiv_2301_02269.toL2CLM_def`,
    `Papers.arxiv_2301_02269.toL2CLM_apply`,
    `Papers.arxiv_2301_02269.toL2CLM_hermiteSchwartzC`,
    `Papers.arxiv_2301_02269.toL2CLM_injective`,
    `Papers.arxiv_2301_02269.denseRange_toL2CLM`
- **Creation, annihilation, and number operators**:
  - `Papers.arxiv_2301_02269.annihilCLM`, `Papers.arxiv_2301_02269.annihilCLM_def`,
    `Papers.arxiv_2301_02269.annihilCLM_apply_apply`,
    `Papers.arxiv_2301_02269.annihilCLM_hermiteSchwartzC`
  - `Papers.arxiv_2301_02269.createCLM`, `Papers.arxiv_2301_02269.createCLM_def`,
    `Papers.arxiv_2301_02269.createCLM_apply_apply`,
    `Papers.arxiv_2301_02269.createCLM_hermiteSchwartzC`
  - `Papers.arxiv_2301_02269.annihilCLM_comp_createCLM_sub`,
    `Papers.arxiv_2301_02269.annihilCLM_createCLM_sub`
  - `Papers.arxiv_2301_02269.numberCLM`, `Papers.arxiv_2301_02269.numberCLM_def`,
    `Papers.arxiv_2301_02269.numberCLM_hermiteSchwartzC`,
    `Papers.arxiv_2301_02269.annihilCLM_comp_createCLM_eq`
- **Formal adjointness & Parseval identities**:
  - `Papers.arxiv_2301_02269.inner_annihilCLM_toL2`,
    `Papers.arxiv_2301_02269.inner_createCLM_toL2`
  - `Papers.arxiv_2301_02269.norm_sq_annihilCLM_toL2`,
    `Papers.arxiv_2301_02269.norm_sq_createCLM_toL2`
  - `Papers.arxiv_2301_02269.inner_hermiteFunctionLp_toL2CLM_numberCLM`,
    `Papers.arxiv_2301_02269.norm_sq_annihilCLM_toL2_eq_tsum`,
    `Papers.arxiv_2301_02269.norm_sq_createCLM_toL2_eq_tsum`

## Source correspondence

Formalizes the bosonic ladder-operator calculus used in
`RWA_22_12_31_arXiv7.tex` (`arXiv:2301.02269v1`):
- Appendix, `lines 339–342`: `annihilCLM`, `createCLM`, `numberCLM`, and canonical commutation
  relation `[a, a†] = I` (`annihilCLM_comp_createCLM_sub`).
- Section 2.1, `lines 561–566`: `L²` norm identities `‖a ψ‖² = ⟪ψ, N ψ⟫` and
  `‖a† ψ‖² = ⟪ψ, (N + 1) ψ⟫` (`norm_sq_annihilCLM_toL2`, `norm_sq_createCLM_toL2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_02269

open MeasureTheory SchwartzMap ContinuousLinearMap
open scoped InnerProductSpace NNReal

/-! ### 1. Complex Hermite Schwartz Functions & 1D `L²(ℝ; ℂ)` Embedding -/

/-- The `n`-th complex-valued Hermite function as an element of `𝓢(ℝ, ℂ)`, obtained by
postcomposing `TauCeti.hermiteSchwartzMap n` with `Complex.ofRealCLM`. -/
noncomputable def hermiteSchwartzC (n : ℕ) : 𝓢(ℝ, ℂ) :=
  (TauCeti.hermiteSchwartzMap n).postcompCLM Complex.ofRealCLM

/-- Definitional unfolding of `hermiteSchwartzC`. -/
theorem hermiteSchwartzC_def (n : ℕ) :
    hermiteSchwartzC n = (TauCeti.hermiteSchwartzMap n).postcompCLM Complex.ofRealCLM := by
  rfl

/-- Pointwise evaluation of the complex Hermite Schwartz function `hermiteSchwartzC n`. -/
@[simp, grind =]
theorem hermiteSchwartzC_apply (n : ℕ) (x : ℝ) :
    hermiteSchwartzC n x = ((TauCeti.hermiteFunction n x : ℝ) : ℂ) := by
  rw [hermiteSchwartzC_def, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    TauCeti.hermiteSchwartzMap_apply]

/-- Continuous `ℂ`-linear embedding of the complex Schwartz space `𝓢(ℝ, ℂ)` into
`L²(ℝ; ℂ)` (`Lp ℂ 2 volume`). -/
noncomputable def toL2CLM : 𝓢(ℝ, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)

/-- Definitional unfolding of `toL2CLM`. -/
theorem toL2CLM_def :
    toL2CLM = SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ) := by
  rfl

/-- Pointwise `Lp` coercion of `toL2CLM ψ`. -/
@[grind =]
theorem toL2CLM_apply (ψ : 𝓢(ℝ, ℂ)) :
    toL2CLM ψ = ψ.toLp 2 (volume : Measure ℝ) := by
  rfl

/-- The embedding `toL2CLM` sends `hermiteSchwartzC n` to `TauCeti.hermiteFunctionLp ℂ n`. -/
@[simp, grind =]
theorem toL2CLM_hermiteSchwartzC (n : ℕ) :
    toL2CLM (hermiteSchwartzC n) = TauCeti.hermiteFunctionLp ℂ n := by
  apply Lp.ext
  filter_upwards [(hermiteSchwartzC n).coeFn_toLp 2 volume,
    TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n] with x hx1 hx2
  rw [toL2CLM_apply, hx1, hx2, hermiteSchwartzC_apply]
  rfl

/-- Injectivity of the Schwartz-to-`L²` embedding `toL2CLM`. -/
theorem toL2CLM_injective : Function.Injective toL2CLM := by
  exact SchwartzMap.injective_toLp 2 (volume : Measure ℝ)

/-- Density of the range of `toL2CLM` in `Lp ℂ 2 volume`. -/
theorem denseRange_toL2CLM : DenseRange toL2CLM := by
  have h := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (by norm_num) (μ := volume)
  have hrange : Set.range ⇑(SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)) =
      Set.range ⇑toL2CLM := by
    ext x
    simp only [Set.mem_range, SchwartzMap.toLpCLM_apply, toL2CLM_apply]
  simpa [DenseRange, hrange] using h

/-! ### 2. Creation, Annihilation, and Number Operators on `𝓢(ℝ, ℂ)` -/

/-- The bosonic annihilation operator `a = (x + d/dx) / √2` on `𝓢(ℝ, ℂ)`. -/
noncomputable def annihilCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) + SchwartzMap.derivCLM ℂ ℂ)

/-- Definitional unfolding of `annihilCLM`. -/
theorem annihilCLM_def :
    annihilCLM = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
      (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) + SchwartzMap.derivCLM ℂ ℂ) := by
  rfl

/-- The bosonic creation operator `a† = (x - d/dx) / √2` on `𝓢(ℝ, ℂ)`. -/
noncomputable def createCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) - SchwartzMap.derivCLM ℂ ℂ)

/-- Definitional unfolding of `createCLM`. -/
theorem createCLM_def :
    createCLM = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
      (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) - SchwartzMap.derivCLM ℂ ℂ) := by
  rfl

private theorem hasTemperateGrowth_ofReal :
    Function.HasTemperateGrowth (fun x : ℝ ↦ (x : ℂ)) :=
  Complex.ofRealCLM.hasTemperateGrowth

/-- Pointwise evaluation of `annihilCLM ψ`. -/
@[simp]
theorem annihilCLM_apply_apply (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    annihilCLM ψ x = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((x : ℂ) * ψ x + deriv ψ x) := by
  rw [annihilCLM_def]
  simp only [smul_apply, add_apply,
    SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_ofReal,
    SchwartzMap.derivCLM_apply, smul_eq_mul]

/-- Pointwise evaluation of `createCLM ψ`. -/
@[simp]
theorem createCLM_apply_apply (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    createCLM ψ x = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((x : ℂ) * ψ x - deriv ψ x) := by
  rw [createCLM_def]
  simp only [smul_apply, sub_apply,
    SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_ofReal,
    SchwartzMap.derivCLM_apply, smul_eq_mul]

private theorem deriv_postcomp_ofRealCLM (f : 𝓢(ℝ, ℝ)) (x : ℝ) :
    deriv (fun y : ℝ ↦ ((f y : ℝ) : ℂ)) x = ((deriv f x : ℝ) : ℂ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (f.hasDerivAt x)).deriv
  simpa [Function.comp_def, Complex.ofRealCLM_apply] using h

private theorem annihilCLM_postcomp_ofRealCLM (f : 𝓢(ℝ, ℝ)) :
    annihilCLM (f.postcompCLM Complex.ofRealCLM) =
      (TauCeti.hermiteAnnihilationCLM f).postcompCLM Complex.ofRealCLM := by
  ext x
  simp only [annihilCLM_apply_apply, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    TauCeti.hermiteAnnihilationCLM_apply_apply]
  rw [show (⇑(f.postcompCLM Complex.ofRealCLM) : ℝ → ℂ) = fun y ↦ ((f y : ℝ) : ℂ) from rfl,
    deriv_postcomp_ofRealCLM]
  push_cast; ring

private theorem createCLM_postcomp_ofRealCLM (f : 𝓢(ℝ, ℝ)) :
    createCLM (f.postcompCLM Complex.ofRealCLM) =
      (TauCeti.hermiteCreationCLM f).postcompCLM Complex.ofRealCLM := by
  ext x
  simp only [createCLM_apply_apply, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    TauCeti.hermiteCreationCLM_apply_apply]
  rw [show (⇑(f.postcompCLM Complex.ofRealCLM) : ℝ → ℂ) = fun y ↦ ((f y : ℝ) : ℂ) from rfl,
    deriv_postcomp_ofRealCLM]
  push_cast; ring

private theorem postcomp_ofRealCLM_smul (c : ℝ) (f : 𝓢(ℝ, ℝ)) :
    (c • f).postcompCLM Complex.ofRealCLM =
      ((c : ℝ) : ℂ) • (f.postcompCLM Complex.ofRealCLM) := by
  ext x; simp [Complex.real_smul]

/-- Annihilation operator action on complex Hermite Schwartz functions:
`a ψₙ = √n ψ_{n - 1}`. -/
@[simp, grind =]
theorem annihilCLM_hermiteSchwartzC (n : ℕ) :
    annihilCLM (hermiteSchwartzC n) =
      ((Real.sqrt (n : ℝ) : ℝ) : ℂ) • hermiteSchwartzC (n - 1) := by
  rw [hermiteSchwartzC_def, annihilCLM_postcomp_ofRealCLM,
    TauCeti.hermiteAnnihilationCLM_apply_hermiteSchwartzMap, postcomp_ofRealCLM_smul,
    ← hermiteSchwartzC_def]

/-- Creation operator action on complex Hermite Schwartz functions:
`a† ψₙ = √(n + 1) ψ_{n + 1}`. -/
@[simp, grind =]
theorem createCLM_hermiteSchwartzC (n : ℕ) :
    createCLM (hermiteSchwartzC n) =
      ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • hermiteSchwartzC (n + 1) := by
  rw [hermiteSchwartzC_def, createCLM_postcomp_ofRealCLM,
    TauCeti.hermiteCreationCLM_apply_hermiteSchwartzMap, postcomp_ofRealCLM_smul,
    ← hermiteSchwartzC_def]

@[simp]
private theorem derivCLM_comp_x_sub_x_comp_derivCLM :
    (SchwartzMap.derivCLM ℂ ℂ).comp (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))) -
        (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))).comp (SchwartzMap.derivCLM ℂ ℂ) =
      ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  ext ψ x
  simp only [sub_apply, comp_apply, id_apply, SchwartzMap.derivCLM_apply,
    SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_ofReal, smul_eq_mul]
  rw [show (⇑(SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ)) ψ) : ℝ → ℂ) =
      fun y : ℝ ↦ (y : ℂ) * ψ y from by
    simpa only [smul_eq_mul] using SchwartzMap.smulLeftCLM_apply hasTemperateGrowth_ofReal ψ]
  have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) x := by
    simpa [Function.comp_def, Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id' x))
  have hderiv : deriv (fun y : ℝ ↦ (y : ℂ) * ψ y) x = ψ x + (x : ℂ) * deriv ψ x := by
    simpa [Pi.mul_def] using (hid.mul (ψ.hasDerivAt x)).deriv
  rw [hderiv]; ring

/-- Canonical commutation relation `[a, a†] = I` on `𝓢(ℝ, ℂ)`. -/
@[simp]
theorem annihilCLM_comp_createCLM_sub :
    annihilCLM.comp createCLM - createCLM.comp annihilCLM =
      ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  let X := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))
  let D := SchwartzMap.derivCLM ℂ ℂ
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hc : c * c = (1 / 2 : ℂ) := by
    dsimp only [c]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    norm_num
  rw [annihilCLM_def, createCLM_def]
  calc
    (c • (X + D)).comp (c • (X - D)) - (c • (X - D)).comp (c • (X + D)) =
        (c * c * 2) • (D.comp X - X.comp D) := by
      simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.add_comp, ContinuousLinearMap.sub_comp]
      module
    _ = ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
      rw [derivCLM_comp_x_sub_x_comp_derivCLM, hc]; norm_num

/-- Pointwise canonical commutation relation `a (a† ψ) - a† (a ψ) = ψ` on `𝓢(ℝ, ℂ)`. -/
theorem annihilCLM_createCLM_sub (ψ : 𝓢(ℝ, ℂ)) :
    annihilCLM (createCLM ψ) - createCLM (annihilCLM ψ) = ψ := by
  exact DFunLike.congr_fun annihilCLM_comp_createCLM_sub ψ

/-- The bosonic number operator `N = a† a` on `𝓢(ℝ, ℂ)`. -/
noncomputable def numberCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  createCLM.comp annihilCLM

/-- Definitional unfolding of `numberCLM`. -/
theorem numberCLM_def : numberCLM = createCLM.comp annihilCLM := by
  rfl

/-- Number operator eigenvalue equation on complex Hermite Schwartz functions:
`N ψₙ = n ψₙ`. -/
@[simp, grind =]
theorem numberCLM_hermiteSchwartzC (n : ℕ) :
    numberCLM (hermiteSchwartzC n) = (n : ℂ) • hermiteSchwartzC n := by
  rw [numberCLM_def, comp_apply, annihilCLM_hermiteSchwartzC]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, map_smul, createCLM_hermiteSchwartzC, smul_smul,
      Nat.cast_add, Nat.cast_one]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl

/-- Relation `a a† = N + I` on `𝓢(ℝ, ℂ)`. -/
theorem annihilCLM_comp_createCLM_eq :
    annihilCLM.comp createCLM = numberCLM + ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  rw [numberCLM_def, ← annihilCLM_comp_createCLM_sub]
  abel

/-! ### 3. Formal Adjointness & Number-Operator Norm Identities on `L²(ℝ; ℂ)` -/

private theorem deriv_conj_apply (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    deriv (fun y : ℝ ↦ starRingEnd ℂ (ψ y)) x = starRingEnd ℂ (deriv ψ x) := by
  have h := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x (ψ.hasDerivAt x)).deriv
  simpa [Function.comp_def, Complex.conjCLE_apply] using h

/-- Formal adjointness of `a` and `a†` on `L²(ℝ; ℂ)`: `⟪a ψ, φ⟫ = ⟪ψ, a† φ⟫`. -/
theorem inner_annihilCLM_toL2 (ψ φ : 𝓢(ℝ, ℂ)) :
    ⟪toL2CLM (annihilCLM ψ), toL2CLM φ⟫_ℂ = ⟪toL2CLM ψ, toL2CLM (createCLM φ)⟫_ℂ := by
  rw [toL2CLM_apply, toL2CLM_apply, toL2CLM_apply, toL2CLM_apply,
    SchwartzMap.inner_toL2_toL2_eq (annihilCLM ψ) φ volume,
    SchwartzMap.inner_toL2_toL2_eq ψ (createCLM φ) volume]
  let ψbar : 𝓢(ℝ, ℂ) := ψ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  let Xψbar : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) ψbar
  have h1 : (fun x : ℝ ↦ ⟪annihilCLM ψ x, φ x⟫_ℂ) =
      fun x : ℝ ↦ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (Xψbar x * φ x + deriv ψbar x * φ x) := by
    ext x
    simp only [RCLike.inner_apply, annihilCLM_apply_apply, map_mul, map_add, map_inv₀,
      Complex.conj_ofReal, Xψbar, SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_ofReal,
      smul_eq_mul]
    have hbar : ψbar x = starRingEnd ℂ (ψ x) := rfl
    have hdbar : deriv ψbar x = starRingEnd ℂ (deriv ψ x) := deriv_conj_apply ψ x
    rw [hbar, hdbar]; ring
  have h2 : (fun x : ℝ ↦ ⟪ψ x, createCLM φ x⟫_ℂ) =
      fun x : ℝ ↦ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (Xψbar x * φ x - ψbar x * deriv φ x) := by
    ext x
    simp only [RCLike.inner_apply, createCLM_apply_apply, Xψbar,
      SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_ofReal, smul_eq_mul]
    have hbar : ψbar x = starRingEnd ℂ (ψ x) := rfl
    rw [hbar]; ring
  rw [h1, h2, integral_const_mul, integral_const_mul]
  congr 1
  have hint1 : Integrable (fun x : ℝ ↦ Xψbar x * φ x) volume :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) Xψbar φ).integrable
  have hint2 : Integrable (fun x : ℝ ↦ deriv ψbar x * φ x) volume :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (SchwartzMap.derivCLM ℂ ℂ ψbar) φ).integrable
  have hint3 : Integrable (fun x : ℝ ↦ ψbar x * deriv φ x) volume :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) ψbar (SchwartzMap.derivCLM ℂ ℂ φ)).integrable
  rw [integral_add hint1 hint2, integral_sub hint1 hint3,
    SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul ψbar φ]
  ring

/-- Formal adjointness of `a†` and `a` on `L²(ℝ; ℂ)`: `⟪a† ψ, φ⟫ = ⟪ψ, a φ⟫`. -/
theorem inner_createCLM_toL2 (ψ φ : 𝓢(ℝ, ℂ)) :
    ⟪toL2CLM (createCLM ψ), toL2CLM φ⟫_ℂ = ⟪toL2CLM ψ, toL2CLM (annihilCLM φ)⟫_ℂ := by
  rw [← inner_conj_symm (x := toL2CLM (createCLM ψ)) (y := toL2CLM φ),
    ← inner_annihilCLM_toL2 φ ψ, inner_conj_symm]

private theorem norm_sq_eq_re_inner_L2 (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re := by
  have h : ⟪u, u⟫_ℂ = (((‖u‖ ^ 2 : ℝ) : ℂ)) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u]
    push_cast
    rfl
  rw [h, Complex.ofReal_re]

/-- Norm-square identity `‖a ψ‖² = Re ⟪ψ, N ψ⟫` on `L²(ℝ; ℂ)`. -/
theorem norm_sq_annihilCLM_toL2 (ψ : 𝓢(ℝ, ℂ)) :
    ‖toL2CLM (annihilCLM ψ)‖ ^ 2 = (⟪toL2CLM ψ, toL2CLM (numberCLM ψ)⟫_ℂ).re := by
  rw [norm_sq_eq_re_inner_L2, inner_annihilCLM_toL2]
  rfl

/-- Norm-square identity `‖a† ψ‖² = Re ⟪ψ, N ψ⟫ + ‖ψ‖²` on `L²(ℝ; ℂ)`. -/
theorem norm_sq_createCLM_toL2 (ψ : 𝓢(ℝ, ℂ)) :
    ‖toL2CLM (createCLM ψ)‖ ^ 2 =
      (⟪toL2CLM ψ, toL2CLM (numberCLM ψ)⟫_ℂ).re + ‖toL2CLM ψ‖ ^ 2 := by
  rw [norm_sq_eq_re_inner_L2, inner_createCLM_toL2]
  have hcc : annihilCLM (createCLM ψ) = numberCLM ψ + ψ := by
    simpa [numberCLM_def] using DFunLike.congr_fun annihilCLM_comp_createCLM_eq ψ
  rw [hcc, map_add, inner_add_right, Complex.add_re, norm_sq_eq_re_inner_L2]

/-- Hermite coordinate action of the annihilation operator:
`⟪ψₙ, a ψ⟫ = √(n + 1) ⟪ψ_{n + 1}, ψ⟫`. -/
theorem inner_hermiteFunctionLp_toL2CLM_annihilCLM (ψ : 𝓢(ℝ, ℂ)) (n : ℕ) :
    ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM (annihilCLM ψ)⟫_ℂ =
      ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) *
        ⟪TauCeti.hermiteFunctionLp ℂ (n + 1), toL2CLM ψ⟫_ℂ := by
  rw [← toL2CLM_hermiteSchwartzC n, ← inner_createCLM_toL2, createCLM_hermiteSchwartzC,
    map_smul, inner_smul_left, toL2CLM_hermiteSchwartzC, Complex.conj_ofReal]

/-- Hermite coordinate action of the creation operator:
`⟪ψₙ, a† ψ⟫ = √n ⟪ψ_{n - 1}, ψ⟫`. -/
theorem inner_hermiteFunctionLp_toL2CLM_createCLM (ψ : 𝓢(ℝ, ℂ)) (n : ℕ) :
    ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM (createCLM ψ)⟫_ℂ =
      ((Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        ⟪TauCeti.hermiteFunctionLp ℂ (n - 1), toL2CLM ψ⟫_ℂ := by
  rw [← toL2CLM_hermiteSchwartzC n, ← inner_annihilCLM_toL2, annihilCLM_hermiteSchwartzC,
    map_smul, inner_smul_left, toL2CLM_hermiteSchwartzC, Complex.conj_ofReal]

/-- Hermite coordinate action of the number operator:
`⟪ψₙ, N ψ⟫ = n ⟪ψₙ, ψ⟫`. -/
theorem inner_hermiteFunctionLp_toL2CLM_numberCLM (ψ : 𝓢(ℝ, ℂ)) (n : ℕ) :
    ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM (numberCLM ψ)⟫_ℂ =
      (n : ℂ) * ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ := by
  rw [← toL2CLM_hermiteSchwartzC n, numberCLM_def, comp_apply, ← inner_annihilCLM_toL2,
    ← inner_createCLM_toL2]
  change ⟪toL2CLM (numberCLM (hermiteSchwartzC n)), toL2CLM ψ⟫_ℂ = _
  rw [numberCLM_hermiteSchwartzC, map_smul, inner_smul_left, toL2CLM_hermiteSchwartzC, map_natCast]

private theorem hasSum_nat_mul_norm_sq_inner_toL2CLM (ψ : 𝓢(ℝ, ℂ)) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖ ^ 2)
      (‖toL2CLM (annihilCLM ψ)‖ ^ 2) := by
  have hparseval := (TauCeti.hermiteHilbertBasis ℂ).hasSum_inner_mul_inner
    (toL2CLM ψ) (toL2CLM (numberCLM ψ))
  have hre := Complex.reCLM.hasSum hparseval
  simp only [Complex.reCLM_apply] at hre
  rw [← norm_sq_annihilCLM_toL2 ψ] at hre
  refine hre.congr_fun fun n ↦ ?_
  rw [TauCeti.coe_hermiteHilbertBasis, inner_hermiteFunctionLp_toL2CLM_numberCLM ψ n]
  set w : ℂ := ⟪toL2CLM ψ, TauCeti.hermiteFunctionLp ℂ n⟫_ℂ
  have hw : ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ = starRingEnd ℂ w :=
    (inner_conj_symm _ _).symm
  rw [hw, Complex.norm_conj]
  have hprod : w * ((n : ℂ) * starRingEnd ℂ w) = (((n : ℝ) * ‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [hprod, Complex.ofReal_re]

/-- Parseval series identity for the annihilation operator:
`‖a ψ‖² = ∑' n, n ‖⟪ψₙ, ψ⟫‖²`. -/
theorem norm_sq_annihilCLM_toL2_eq_tsum (ψ : 𝓢(ℝ, ℂ)) :
    ‖toL2CLM (annihilCLM ψ)‖ ^ 2 =
      ∑' n : ℕ, (n : ℝ) * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖ ^ 2 := by
  exact (hasSum_nat_mul_norm_sq_inner_toL2CLM ψ).tsum_eq.symm

/-- Parseval series identity for the creation operator:
`‖a† ψ‖² = ∑' n, (n + 1) ‖⟪ψₙ, ψ⟫‖²`. -/
theorem norm_sq_createCLM_toL2_eq_tsum (ψ : 𝓢(ℝ, ℂ)) :
    ‖toL2CLM (createCLM ψ)‖ ^ 2 =
      ∑' n : ℕ, ((n : ℝ) + 1) * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖ ^ 2 := by
  have h1 := hasSum_nat_mul_norm_sq_inner_toL2CLM ψ
  have h2 : HasSum (fun n : ℕ ↦ ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖ ^ 2)
      (‖toL2CLM ψ‖ ^ 2) := by
    rw [← TauCeti.tsum_norm_sq_inner_hermiteFunctionLp (toL2CLM ψ)]
    exact (TauCeti.summable_norm_sq_inner_hermiteFunctionLp (toL2CLM ψ)).hasSum
  have hadd : HasSum
      (fun n : ℕ ↦ ((n : ℝ) + 1) * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖ ^ 2)
      (‖toL2CLM (annihilCLM ψ)‖ ^ 2 + ‖toL2CLM ψ‖ ^ 2) :=
    (h1.add h2).congr_fun fun n ↦ by ring
  rw [norm_sq_createCLM_toL2 ψ, ← norm_sq_annihilCLM_toL2 ψ]
  exact hadd.tsum_eq.symm

end Papers.arxiv_2301_02269
