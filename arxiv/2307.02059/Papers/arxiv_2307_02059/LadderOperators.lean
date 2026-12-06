module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fattah Sakuldee, Behnam Tonekaboni, "Noise
   Decoupling for State Transfer in Continuous Variable Systems", arXiv:2307.02059 (v1),
   https://arxiv.org/abs/2307.02059v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02059.Channels
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Bosonic Ladder Operators, Canonical Commutation Relations, and Fock Basis

Foundational continuous-variable operator definitions on `CVHilbert := L²(ℝ; ℂ)` and its Schwartz
core `𝓢(ℝ, ℂ)` for `arXiv:2307.02059v1`:

* Phase-space complex coordinate `phaseCoord x p = (x + i p) / √2` (Sec. 2.3, `main.tex:115`).
* Complexified Hermite Schwartz functions `hermiteSchwartzℂ n`, vacuum vector `vacuumVec`, and
  vacuum density state `vacuumState`.
* Position `posOp`, momentum `momOp`, annihilation `annihilateOp`, creation `createOp`, and
  number `numberOp` on `𝓢(ℝ, ℂ)`, satisfying `[x̂, p̂] = i`, `[â, â†] = 1`, and Fock ladder
  identities on `hermiteSchwartzℂ n`.

## Main declarations

* `Papers.arxiv_2307_02059.phaseCoord`
* `Papers.arxiv_2307_02059.hermiteSchwartzℂ`
* `Papers.arxiv_2307_02059.vacuumVec`, `Papers.arxiv_2307_02059.vacuumState`
* `Papers.arxiv_2307_02059.posOp`, `Papers.arxiv_2307_02059.momOp`
* `Papers.arxiv_2307_02059.annihilateOp`, `Papers.arxiv_2307_02059.createOp`,
  `Papers.arxiv_2307_02059.numberOp`

## Source correspondence

* `sec:setup` (`\label{sec:setup}`, `main.tex:75–78`, Eq. `(2)`): `posOp`, `momOp`, `annihilateOp`,
  `createOp`, `posOp_momOp_commutator`, `annihilateOp_createOp_commutator`,
  `annihilateOp_hermiteSchwartzℂ`, `createOp_hermiteSchwartzℂ`.
* `sec:frame` (`main.tex:115`): `phaseCoord`.
* `sec:numerical` (`main.tex:598`): `vacuumVec`, `vacuumState`, `isDensityState_vacuumState`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2307_02059

open MeasureTheory ContinuousLinearMap SchwartzMap TauCeti
open Compat

/-! ### Phase-space coordinates and Hermite Schwartz basis -/

/-- Phase-space complex coordinate `α(x, p) = (x + i p) / √2` (Sec. 2.3, `main.tex:115`). -/
def phaseCoord (x p : ℝ) : ℂ :=
  ((x : ℂ) + Complex.I * (p : ℂ)) / (Real.sqrt 2 : ℂ)

@[simp, grind =]
theorem phaseCoord_re (x p : ℝ) : (phaseCoord x p).re = x / Real.sqrt 2 := by
  rw [phaseCoord, Complex.div_ofReal_re]
  simp

@[simp, grind =]
theorem phaseCoord_im (x p : ℝ) : (phaseCoord x p).im = p / Real.sqrt 2 := by
  rw [phaseCoord, Complex.div_ofReal_im]
  simp

@[simp]
theorem phaseCoord_zero : phaseCoord 0 0 = 0 := by
  simp [phaseCoord]

@[simp]
theorem phaseCoord_add (x₁ p₁ x₂ p₂ : ℝ) :
    phaseCoord (x₁ + x₂) (p₁ + p₂) = phaseCoord x₁ p₁ + phaseCoord x₂ p₂ := by
  simp only [phaseCoord, Complex.ofReal_add]
  ring

@[simp]
theorem phaseCoord_neg (x p : ℝ) : phaseCoord (-x) (-p) = -phaseCoord x p := by
  simp only [phaseCoord, Complex.ofReal_neg]
  ring

/-- Complexified `n`-th Hermite function as a Schwartz function `𝓢(ℝ, ℂ)`. -/
def hermiteSchwartzℂ (n : ℕ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM (TauCeti.hermiteSchwartzMap n)

@[simp, grind =]
theorem hermiteSchwartzℂ_apply (n : ℕ) (x : ℝ) :
    hermiteSchwartzℂ n x = (TauCeti.hermiteFunction n x : ℂ) := by
  simp [hermiteSchwartzℂ]

/-- Embedding `hermiteSchwartzℂ n` into `L²(ℝ; ℂ)` gives `TauCeti.hermiteFunctionLp ℂ n`. -/
theorem toLp_hermiteSchwartzℂ (n : ℕ) :
    (hermiteSchwartzℂ n).toLp 2 = TauCeti.hermiteFunctionLp ℂ n := by
  apply Lp.ext
  filter_upwards [SchwartzMap.coeFn_toLp (hermiteSchwartzℂ n) 2 volume,
    TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n] with x hx1 hx2
  rw [hx1, hx2, hermiteSchwartzℂ_apply]
  rfl

/-- Vacuum vector `|0⟩ = hermiteFunctionLp ℂ 0` in `CVHilbert`. -/
def vacuumVec : CVHilbert := TauCeti.hermiteFunctionLp ℂ 0

theorem vacuumVec_def : vacuumVec = TauCeti.hermiteFunctionLp ℂ 0 := vacuumVec.eq_1

theorem norm_vacuumVec : ‖vacuumVec‖ = 1 :=
  TauCeti.norm_hermiteFunctionLp_zero

/-- Vacuum density state `ρ_vac = |0⟩⟨0|` (Sec. 5, `main.tex:598`). -/
def vacuumState : TraceClassEnd CVHilbert :=
  TauCeti.traceClassRankOne vacuumVec vacuumVec

theorem vacuumState_def : vacuumState = TauCeti.traceClassRankOne vacuumVec vacuumVec :=
  vacuumState.eq_1

theorem isDensityState_vacuumState : IsDensityState vacuumState :=
  TauCeti.isDensityState_traceClassRankOne norm_vacuumVec

/-! ### Canonical position, momentum, annihilation, and creation operators on `𝓢(ℝ, ℂ)` -/

/-- Position operator `(x̂ ψ)(x) = x ψ(x)` on `𝓢(ℝ, ℂ)` (Sec. 2.2). -/
def posOp : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))

/-- Momentum operator `(p̂ ψ)(x) = -i ∂ₓ ψ(x)` on `𝓢(ℝ, ℂ)` (Sec. 2.2). -/
def momOp : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (-Complex.I) • SchwartzMap.derivCLM ℂ ℂ

/-- Bosonic annihilation operator `â = (1/√2)(x̂ + i p̂)` on `𝓢(ℝ, ℂ)` (Sec. 2.2). -/
def annihilateOp : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (posOp + Complex.I • momOp)

/-- Bosonic creation operator `â† = (1/√2)(x̂ - i p̂)` on `𝓢(ℝ, ℂ)` (Sec. 2.2). -/
def createOp : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (posOp - Complex.I • momOp)

/-- Bosonic number operator `N̂ = â† â` on `𝓢(ℝ, ℂ)`. -/
def numberOp : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  createOp.comp annihilateOp

@[simp]
theorem posOp_apply (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) : posOp ψ x = (x : ℂ) * ψ x := by
  have ht : Function.HasTemperateGrowth (fun y : ℝ ↦ (y : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth
  simp [posOp, SchwartzMap.smulLeftCLM_apply_apply ht]

@[simp]
theorem momOp_apply (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) : momOp ψ x = -Complex.I * deriv (ψ : ℝ → ℂ) x := by
  simp [momOp, SchwartzMap.derivCLM_apply]

@[simp]
theorem annihilateOp_apply (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    annihilateOp ψ x = (Real.sqrt 2 : ℂ)⁻¹ * ((x : ℂ) * ψ x + deriv (ψ : ℝ → ℂ) x) := by
  simp only [annihilateOp, smul_apply, add_apply, posOp_apply, momOp_apply, smul_eq_mul]
  have hi : Complex.I * (-Complex.I * deriv (ψ : ℝ → ℂ) x) = deriv (ψ : ℝ → ℂ) x := by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rw [hi]

@[simp]
theorem createOp_apply (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    createOp ψ x = (Real.sqrt 2 : ℂ)⁻¹ * ((x : ℂ) * ψ x - deriv (ψ : ℝ → ℂ) x) := by
  simp only [createOp, smul_apply, sub_apply, posOp_apply, momOp_apply, smul_eq_mul]
  have hi : Complex.I * (-Complex.I * deriv (ψ : ℝ → ℂ) x) = deriv (ψ : ℝ → ℂ) x := by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rw [hi]

/-- Canonical commutation relation `[x̂, p̂] = i · 1` on `𝓢(ℝ, ℂ)` (Sec. 2.2, `main.tex:78`). -/
theorem posOp_momOp_commutator :
    posOp.comp momOp - momOp.comp posOp = Complex.I • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  ext ψ x
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, posOp_apply, momOp_apply]
  have hd : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * ψ y)
      ((1 : ℂ) * ψ x + (x : ℂ) * deriv (ψ : ℝ → ℂ) x) x := by
    have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) x :=
      Complex.ofRealCLM.hasDerivAt
    have hψ : HasDerivAt (ψ : ℝ → ℂ) (deriv (ψ : ℝ → ℂ) x) x :=
      ψ.differentiableAt.hasDerivAt
    exact hx.mul hψ
  have hderiv : deriv (fun y : ℝ ↦ posOp ψ y) x = ψ x + (x : ℂ) * deriv (ψ : ℝ → ℂ) x := by
    have hfun : (fun y : ℝ ↦ posOp ψ y) = fun y : ℝ ↦ (y : ℂ) * ψ y := by
      funext y; exact posOp_apply ψ y
    rw [hfun, hd.deriv, one_mul]
  change (x : ℂ) * (-Complex.I * deriv (ψ : ℝ → ℂ) x) -
      (-Complex.I * deriv (fun y : ℝ ↦ posOp ψ y) x) = Complex.I * ψ x
  rw [hderiv]
  ring

/-- Canonical commutation relation `[â, â†] = 1` on `𝓢(ℝ, ℂ)` (Sec. 2.2, `main.tex:78`). -/
theorem annihilateOp_createOp_commutator :
    annihilateOp.comp createOp - createOp.comp annihilateOp =
      ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  ext ψ x
  have hxp := DFunLike.congr_fun (DFunLike.congr_fun posOp_momOp_commutator ψ) x
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul] at hxp
  have hcomm : posOp (momOp ψ) x - momOp (posOp ψ) x = Complex.I * ψ x := hxp
  have hsqrt : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hid : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← sq, hsqrt]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  change annihilateOp (createOp ψ) x - createOp (annihilateOp ψ) x = ψ x
  simp only [annihilateOp, createOp, smul_apply, add_apply, sub_apply, smul_eq_mul,
    map_add, map_sub, map_smul]
  have hcomb :
      (Real.sqrt 2 : ℂ)⁻¹ *
          ((Real.sqrt 2 : ℂ)⁻¹ * (posOp (posOp ψ) x + Complex.I * momOp (posOp ψ) x) -
            Complex.I * ((Real.sqrt 2 : ℂ)⁻¹ *
              (posOp (momOp ψ) x + Complex.I * momOp (momOp ψ) x))) -
        (Real.sqrt 2 : ℂ)⁻¹ *
          ((Real.sqrt 2 : ℂ)⁻¹ * (posOp (posOp ψ) x - Complex.I * momOp (posOp ψ) x) +
            Complex.I * ((Real.sqrt 2 : ℂ)⁻¹ *
              (posOp (momOp ψ) x - Complex.I * momOp (momOp ψ) x)))
        = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
            (-2 * Complex.I * (posOp (momOp ψ) x - momOp (posOp ψ) x)) := by ring
  rw [hcomb, hid, hcomm]
  calc
    (2 : ℂ)⁻¹ * (-2 * Complex.I * (Complex.I * ψ x))
      = -((2 : ℂ)⁻¹ * 2) * (Complex.I * Complex.I) * ψ x := by ring
    _ = ψ x := by rw [inv_mul_cancel₀ (by norm_num), Complex.I_mul_I]; ring

/-- Annihilation ladder identity `â φₙ = √n φₙ₋₁` on `hermiteSchwartzℂ`
(Sec. 2.2, `main.tex:78`). -/
@[simp]
theorem annihilateOp_hermiteSchwartzℂ (n : ℕ) :
    annihilateOp (hermiteSchwartzℂ n) = (Real.sqrt n : ℂ) • hermiteSchwartzℂ (n - 1) := by
  ext x
  have h := DFunLike.congr_fun (TauCeti.mul_add_deriv_hermiteSchwartzMap n) x
  simp only [add_apply, smul_apply, smul_eq_mul,
    SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id',
    SchwartzMap.derivCLM_apply, TauCeti.coe_hermiteSchwartzMap] at h
  have hderiv : deriv (fun y : ℝ ↦ (TauCeti.hermiteFunction n y : ℂ)) x =
      ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) := by
    have hd := (TauCeti.hasDerivAt_hermiteFunction n x).ofReal_comp
    have hd2 := (TauCeti.hasDerivAt_hermiteFunction n x).deriv
    rw [hd.deriv, hd2]
  simp only [annihilateOp_apply, hermiteSchwartzℂ_apply, smul_apply, smul_eq_mul]
  have hfun : (hermiteSchwartzℂ n : ℝ → ℂ) = fun y : ℝ ↦ (TauCeti.hermiteFunction n y : ℂ) := by
    funext y; exact hermiteSchwartzℂ_apply n y
  rw [hfun, hderiv]
  have hC : (x : ℂ) * (TauCeti.hermiteFunction n x : ℂ) +
      ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) =
      ((Real.sqrt (2 * (n : ℝ)) * TauCeti.hermiteFunction (n - 1) x : ℝ) : ℂ) := by
    exact_mod_cast h
  rw [hC, Complex.ofReal_mul, Real.sqrt_mul (by norm_num), Complex.ofReal_mul]
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
  calc
    (Real.sqrt 2 : ℂ)⁻¹ *
        (((Real.sqrt 2 : ℂ) * (Real.sqrt n : ℂ)) * (TauCeti.hermiteFunction (n - 1) x : ℂ))
      = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)) *
          ((Real.sqrt n : ℂ) * (TauCeti.hermiteFunction (n - 1) x : ℂ)) := by ring
    _ = (Real.sqrt n : ℂ) * (TauCeti.hermiteFunction (n - 1) x : ℂ) := by
      rw [inv_mul_cancel₀ hsqrt2, one_mul]

theorem annihilateOp_hermiteSchwartzℂ_zero : annihilateOp (hermiteSchwartzℂ 0) = 0 := by
  simp

/-- Creation ladder identity `â† φₙ = √(n + 1) φₙ₊₁` on `hermiteSchwartzℂ`
(Sec. 2.2, `main.tex:78`). -/
@[simp]
theorem createOp_hermiteSchwartzℂ (n : ℕ) :
    createOp (hermiteSchwartzℂ n) = (Real.sqrt ((n : ℝ) + 1) : ℂ) • hermiteSchwartzℂ (n + 1) := by
  ext x
  have h := DFunLike.congr_fun (TauCeti.mul_sub_deriv_hermiteSchwartzMap n) x
  simp only [sub_apply, smul_apply, smul_eq_mul,
    SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id',
    SchwartzMap.derivCLM_apply, TauCeti.coe_hermiteSchwartzMap] at h
  have hderiv : deriv (fun y : ℝ ↦ (TauCeti.hermiteFunction n y : ℂ)) x =
      ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) := by
    have hd := (TauCeti.hasDerivAt_hermiteFunction n x).ofReal_comp
    have hd2 := (TauCeti.hasDerivAt_hermiteFunction n x).deriv
    rw [hd.deriv, hd2]
  simp only [createOp_apply, hermiteSchwartzℂ_apply, smul_apply, smul_eq_mul]
  have hfun : (hermiteSchwartzℂ n : ℝ → ℂ) = fun y : ℝ ↦ (TauCeti.hermiteFunction n y : ℂ) := by
    funext y; exact hermiteSchwartzℂ_apply n y
  rw [hfun, hderiv]
  have hC : (x : ℂ) * (TauCeti.hermiteFunction n x : ℂ) -
      ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) =
      ((Real.sqrt (2 * ((n : ℝ) + 1)) * TauCeti.hermiteFunction (n + 1) x : ℝ) : ℂ) := by
    exact_mod_cast h
  rw [hC, Complex.ofReal_mul, Real.sqrt_mul (by norm_num), Complex.ofReal_mul]
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
  calc
    (Real.sqrt 2 : ℂ)⁻¹ *
        (((Real.sqrt 2 : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ)) *
          (TauCeti.hermiteFunction (n + 1) x : ℂ))
      = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)) *
          ((Real.sqrt ((n : ℝ) + 1) : ℂ) * (TauCeti.hermiteFunction (n + 1) x : ℂ)) := by ring
    _ = (Real.sqrt ((n : ℝ) + 1) : ℂ) * (TauCeti.hermiteFunction (n + 1) x : ℂ) := by
      rw [inv_mul_cancel₀ hsqrt2, one_mul]

/-- Number operator eigenvalue identity `â† â φₙ = n φₙ` on `hermiteSchwartzℂ`. -/
@[simp]
theorem numberOp_hermiteSchwartzℂ (n : ℕ) :
    numberOp (hermiteSchwartzℂ n) = (n : ℂ) • hermiteSchwartzℂ n := by
  cases n with
  | zero =>
    simp [numberOp]
  | succ k =>
    simp only [numberOp, ContinuousLinearMap.comp_apply, annihilateOp_hermiteSchwartzℂ,
      Nat.add_sub_cancel, map_smul, createOp_hermiteSchwartzℂ, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, Nat.cast_succ, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl

/-- Helper: iteration of a `ℂ`-linear map commutes with scalar multiplication. -/
theorem iterate_clm_smul {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (T : E →L[ℂ] E) (p : ℕ) (c : ℂ) (φ : E) :
    (T^[p]) (c • φ) = c • (T^[p]) φ := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

/-- Repeated annihilation on Hermite basis states: `â^p |n⟩` lowers to `|n - p⟩` with a
nonnegative scalar factor, vanishing when `n < p`. -/
theorem annihilateOp_pow_hermiteSchwartzℂ (p n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ (n < p → c = 0) ∧
      (annihilateOp^[p]) (hermiteSchwartzℂ n) = (c : ℂ) • hermiteSchwartzℂ (n - p) := by
  induction p generalizing n with
  | zero =>
    exact ⟨1, zero_le_one, fun h ↦ absurd h (Nat.not_lt_zero n), by simp⟩
  | succ p ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨c₁, hc₁_nonneg, hc₁_lt, h₁⟩ := ih (n - 1)
    rw [annihilateOp_hermiteSchwartzℂ, iterate_clm_smul, h₁, smul_smul]
    refine ⟨c₁ * Real.sqrt n, mul_nonneg hc₁_nonneg (Real.sqrt_nonneg n), fun hlt ↦ ?_, ?_⟩
    · by_cases hn : n = 0
      · subst hn; simp
      · have hlt' : n - 1 < p := by omega
        simp [hc₁_lt hlt']
    · rw [Nat.sub_sub, add_comm 1 p, Complex.ofReal_mul, mul_comm]

/-- Repeated creation on Hermite basis states: `(â†)^p |n⟩` raises to `|n + p⟩` with a
nonnegative scalar factor. -/
theorem createOp_pow_hermiteSchwartzℂ (p n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧
      (createOp^[p]) (hermiteSchwartzℂ n) = (c : ℂ) • hermiteSchwartzℂ (n + p) := by
  induction p generalizing n with
  | zero =>
    exact ⟨1, zero_le_one, by simp⟩
  | succ p ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨c₁, hc₁_nonneg, h₁⟩ := ih (n + 1)
    rw [createOp_hermiteSchwartzℂ, iterate_clm_smul, h₁, smul_smul]
    refine ⟨c₁ * Real.sqrt ((n : ℝ) + 1), mul_nonneg hc₁_nonneg (Real.sqrt_nonneg _), ?_⟩
    rw [add_assoc, add_comm 1 p, Complex.ofReal_mul, mul_comm]

end Papers.arxiv_2307_02059
