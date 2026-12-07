module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Escorcia, Erwin Suazo, "On explicit
   soliton solutions and blow-up for coupled variable coefficient nonlinear Schr\"{o}dinger
   equations", arXiv:2310.14440 (v2), https://arxiv.org/abs/2310.14440. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2310_14440.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-! # Classical Soliton and Rogue Wave Solutions of the Manakov System

Explicit dark-bright soliton and type I and type II rogue wave solutions of the focusing Manakov
coupled nonlinear Schrödinger system, with joint `C^∞` smoothness on `ℝ × ℝ`, sum-of-squares
denominator positivity, and dark-bright prefactor characterization, under standard Lean axioms.

## Main declarations

- `manakovDarkBrightShift`, `manakovDark`, `manakovBright`, `manakovBrightPaper`,
  `contDiff_manakovDark`, `contDiff_manakovBright`, `solvesManakov1D_darkBright`,
  `solvesManakov1D_darkBrightPaper_iff`, `not_solvesManakov1D_darkBrightPaper_fig5`.
- `rogueWaveIDenom`, `rogueWaveIChi`, `rogueWaveIPhi`, `rogueWaveIDenom_ge_one`,
  `contDiff_rogueWaveIChi`, `contDiff_rogueWaveIPhi`, `solvesManakov1D_rogueWaveI`.
- `rogueWaveIIDenom`, `rogueWaveIIG1`, `rogueWaveIIG2`, `rogueWaveIIH1`, `rogueWaveIIH2`,
  `rogueWaveIIChi`, `rogueWaveIIPhi`, `one_third_le_rogueWaveIIDenom`, `contDiff_rogueWaveIIChi`,
  `contDiff_rogueWaveIIPhi`, `solvesManakov1D_rogueWaveII`.

## Source correspondence

- `main2.tex` (`arXiv:2310.14440v2`), Section 2:
  `\ref{ManakovSystem1}`–`\ref{ManakovSystem2}`, `\ref{Dark_Brighta}`–`\ref{Dark_Brightb}`,
  `\ref{RWIa}`–`\ref{RWIb}`, `\ref{RWIIa}`–`\ref{RWIIb}`, and Figure `\ref{Fig5}`.

## Formalization Notes

In `\ref{Dark_Brightb}` (`main2.tex`, line 150, `arXiv:2310.14440v2`), the prefactor
`-4 C^2 (a_3 + i b_3)` solves `\ref{ManakovSystem1}`–`\ref{ManakovSystem2}` for
`(a_3, b_3) ≠ (0, 0)` iff `C = 0 ∨ 8 C^2 (a_3^2 + b_3^2) = 1`
(`solvesManakov1D_darkBrightPaper_iff`), failing for Figure `\ref{Fig5}` (`C = 1, e = -1, a_3 = 1,
b_3 = 1`; `not_solvesManakov1D_darkBrightPaper_fig5`). The normalized prefactor
`-(√2 C / √(a_3^2 + b_3^2)) (a_3 + i b_3)` (`manakovBright`) solves the system for all parameters
with `a_3^2 + b_3^2 ≠ 0` (`solvesManakov1D_darkBright`).
-/

public section

namespace Papers.arxiv_2310_14440

open Complex Real

/-! ### Private Calculus Helpers -/

private lemma ofReal_hasDerivAt {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ (f y : ℂ)) (f' : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf
private lemma hasDerivAt_affine (f : ℝ → ℝ) (a b x : ℝ) (hf : ∀ y, f y = a * y + b) :
    HasDerivAt f a x := by
  rw [funext hf]; exact (((hasDerivAt_id x).const_mul a).add_const b).congr_deriv (mul_one a)
private noncomputable def expPhase (p q y : ℝ) : ℂ := Complex.exp (I * ((p * y + q : ℝ) : ℂ))
private lemma hasDerivAt_expPhase (p q y : ℝ) :
    HasDerivAt (expPhase p q) (I * (p : ℂ) * expPhase p q y) y :=
  ((Complex.hasDerivAt_exp _).comp y
    ((ofReal_hasDerivAt (hasDerivAt_affine _ p q y fun _ ↦ rfl)).const_mul I)).congr_deriv
    (by simp only [expPhase]; ring)
private lemma hasDerivAt_mul_expPhase {w : ℝ → ℂ} {w' : ℂ} (p q : ℝ) {y : ℝ}
    (hw : HasDerivAt w w' y) :
    HasDerivAt (fun z ↦ w z * expPhase p q z) ((w' + I * (p : ℂ) * w y) * expPhase p q y) y :=
  (hw.mul (hasDerivAt_expPhase p q y)).congr_deriv (by ring)
private lemma hasDerivAt_deriv_mul_expPhase {w w₁ : ℝ → ℂ} {w₂ : ℂ} (p q : ℝ) {z : ℝ}
    (hw₁ : ∀ y, HasDerivAt w (w₁ y) y) (hw₂ : HasDerivAt w₁ w₂ z) :
    HasDerivAt (fun y ↦ deriv (fun x ↦ w x * expPhase p q x) y)
      ((w₂ + 2 * I * (p : ℂ) * w₁ z - (p : ℂ) ^ 2 * w z) * expPhase p q z) z := by
  have hfun : (fun y ↦ deriv (fun x ↦ w x * expPhase p q x) y) =
      fun y ↦ (w₁ y + I * (p : ℂ) * w y) * expPhase p q y :=
    funext fun y ↦ (hasDerivAt_mul_expPhase p q (hw₁ y)).deriv
  rw [hfun]
  refine (hasDerivAt_mul_expPhase p q (hw₂.add ((hw₁ z).const_mul (I * (p : ℂ))))).congr_deriv ?_
  dsimp only [Pi.add_apply]
  linear_combination ((p : ℂ) ^ 2 * w z * expPhase p q z) * Complex.I_sq
private lemma contDiff_ofReal_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) : ContDiff ℝ n (fun x ↦ (f x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf
private lemma contDiff_exp_I_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ Complex.exp (I * (f x : ℂ))) :=
  Complex.contDiff_exp.comp ((contDiff_const (c := I)).mul (contDiff_ofReal_comp hf))
private lemma contDiff_travelingWave {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (C e E ω : ℝ) (α : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun ξ τ ↦
      α * (g (C * (ξ - 2 * e * τ) + E) : ℂ) * Complex.exp (I * ((e * ξ + ω * τ : ℝ) : ℂ))) :=
  ((contDiff_const (c := α)).mul (contDiff_ofReal_comp (hg.comp
    ((contDiff_const.mul (contDiff_fst.sub (contDiff_const.mul contDiff_snd))).add
      contDiff_const)))).mul
    (contDiff_exp_I_ofReal ((contDiff_const.mul contDiff_fst).add
      (contDiff_const.mul contDiff_snd)))
private lemma differentiable_of_contDiff_uncurry {χ : ℝ → ℝ → ℂ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry χ)) (ξ τ : ℝ) :
    DifferentiableAt ℝ (Function.uncurry χ) (ξ, τ) ∧
      DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ χ z τ) y) ξ :=
  ⟨(hχ.differentiable (by simp)) (ξ, τ), ((hχ.comp (contDiff_id.prodMk contDiff_const)).of_le
    (WithTop.coe_le_coe.mpr le_top)).differentiable_deriv_two ξ⟩
private lemma sq_norm_ofReal_add_I_mul (a b : ℝ) :
    ‖(a : ℂ) + I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
private lemma sq_norm_ofReal (r : ℝ) : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
private noncomputable def manakovLHS (χ : ℝ → ℝ → ℂ) (N ξ τ : ℝ) : ℂ :=
  I * deriv (fun σ ↦ χ ξ σ) τ + deriv (fun y ↦ deriv (fun z ↦ χ z τ) y) ξ +
    ((2 * N : ℝ) : ℂ) * χ ξ τ

private lemma traveling_wave_lhs {g g₁ g₂ : ℝ → ℝ} (hg₁ : ∀ x, HasDerivAt g (g₁ x) x)
    (hg₂ : ∀ x, HasDerivAt g₁ (g₂ x) x) (C e E ω N : ℝ) (α : ℂ) (ξ τ : ℝ) :
    let ζ : ℝ := C * (ξ - 2 * e * τ) + E
    manakovLHS (fun y σ ↦ α * (g (C * (y - 2 * e * σ) + E) : ℂ) *
        Complex.exp (I * ((e * y + ω * σ : ℝ) : ℂ))) N ξ τ =
      α * ((C ^ 2 * g₂ ζ + (2 * N - ω - e ^ 2) * g ζ : ℝ) : ℂ) *
        Complex.exp (I * ((e * ξ + ω * τ : ℝ) : ℂ)) := by
  intro ζ; dsimp only [manakovLHS]
  let ψ (y σ : ℝ) : ℂ := α * (g (C * (y - 2 * e * σ) + E) : ℂ) *
    Complex.exp (I * ((e * y + ω * σ : ℝ) : ℂ))
  have hfun_σ : (fun σ ↦ ψ ξ σ) = fun σ ↦
      (α * (g (C * (ξ - 2 * e * σ) + E) : ℂ)) * expPhase ω (e * ξ) σ := by
    ext σ; simp only [ψ, expPhase]; congr 2; push_cast; ring
  have hlin_σ := hasDerivAt_affine (fun σ ↦ C * (ξ - 2 * e * σ) + E) (-2 * C * e)
    (C * ξ + E) τ fun _ ↦ by ring
  have hw_σ : HasDerivAt (fun σ ↦ α * (g (C * (ξ - 2 * e * σ) + E) : ℂ))
      (α * ((-2 * C * e * g₁ ζ : ℝ) : ℂ)) τ :=
    ((ofReal_hasDerivAt ((hg₁ ζ).comp τ hlin_σ)).const_mul α).congr_deriv (by push_cast; ring)
  have hlin_y := fun y ↦ hasDerivAt_affine (fun z ↦ C * (z - 2 * e * τ) + E) C
    (E - 2 * C * e * τ) y fun _ ↦ by ring
  have hw₁ : ∀ y, HasDerivAt (fun z ↦ α * (g (C * (z - 2 * e * τ) + E) : ℂ))
      (α * ((C * g₁ (C * (y - 2 * e * τ) + E) : ℝ) : ℂ)) y := fun y ↦
    ((ofReal_hasDerivAt ((hg₁ _).comp y (hlin_y y))).const_mul α).congr_deriv (by push_cast; ring)
  have hw₂ : HasDerivAt (fun y ↦ α * ((C * g₁ (C * (y - 2 * e * τ) + E) : ℝ) : ℂ))
      (α * ((C ^ 2 * g₂ ζ : ℝ) : ℂ)) ξ :=
    ((ofReal_hasDerivAt (((hg₂ ζ).comp ξ (hlin_y ξ)).const_mul C)).const_mul α).congr_deriv
      (by push_cast; ring)
  have hexp₁ : expPhase ω (e * ξ) τ = Complex.exp (I * ((e * ξ + ω * τ : ℝ) : ℂ)) := by
    simp only [expPhase]; congr 2; push_cast; ring
  change I * deriv (fun σ ↦ ψ ξ σ) τ + deriv (fun y ↦ deriv (fun z ↦ ψ z τ) y) ξ +
    ((2 * N : ℝ) : ℂ) * ψ ξ τ = _
  have hfun_y : (fun z ↦ ψ z τ) =
      fun z ↦ (α * (g (C * (z - 2 * e * τ) + E) : ℂ)) * expPhase e (ω * τ) z := by
    ext z; simp only [ψ, expPhase]
  rw [hfun_σ, (hasDerivAt_mul_expPhase ω (e * ξ) hw_σ).deriv, hfun_y,
    (hasDerivAt_deriv_mul_expPhase e (ω * τ) hw₁ hw₂).deriv, hexp₁]
  simp only [expPhase, ψ, ζ]; push_cast
  linear_combination (α * (ω : ℂ) * (g (C * (ξ - 2 * e * τ) + E) : ℂ) *
    Complex.exp (I * ((e : ℂ) * ξ + ω * τ))) * Complex.I_sq

/-! ### Dark-Bright Soliton Solutions -/

/-- Logarithmic phase shift `E = (1 / 2) * log ((a₃ ^ 2 + b₃ ^ 2) / (2 * C ^ 2))`. -/
noncomputable def manakovDarkBrightShift (C a₃ b₃ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((a₃ ^ 2 + b₃ ^ 2) / (2 * C ^ 2))
/-- Unfolding equation for `manakovDarkBrightShift`. -/
theorem manakovDarkBrightShift_def (C a₃ b₃ : ℝ) :
    manakovDarkBrightShift C a₃ b₃ =
      (1 / 2 : ℝ) * Real.log ((a₃ ^ 2 + b₃ ^ 2) / (2 * C ^ 2)) := by rfl

/-- Dark wavefunction component of the focusing Manakov dark-bright soliton. -/
noncomputable def manakovDark (C e E ξ τ : ℝ) : ℂ :=
  (C : ℂ) * (Real.tanh (C * (ξ - 2 * e * τ) + E) : ℂ) *
    Complex.exp (I * ((e * ξ + (2 * C ^ 2 - e ^ 2) * τ : ℝ) : ℂ))
/-- Unfolding equation for `manakovDark`. -/
theorem manakovDark_def (C e E ξ τ : ℝ) :
    manakovDark C e E ξ τ = (C : ℂ) * (Real.tanh (C * (ξ - 2 * e * τ) + E) : ℂ) *
      Complex.exp (I * ((e * ξ + (2 * C ^ 2 - e ^ 2) * τ : ℝ) : ℂ)) := by rfl

/-- Literal bright component formula with prefactor `-4 * C ^ 2 * (a₃ + i * b₃)`. -/
noncomputable def manakovBrightPaper (C e E a₃ b₃ ξ τ : ℝ) : ℂ :=
  (-4 * (C : ℂ) ^ 2 * ((a₃ : ℂ) + I * (b₃ : ℂ))) * ((Real.cosh (C * (ξ - 2 * e * τ) + E))⁻¹ : ℂ) *
    Complex.exp (I * ((e * ξ + (3 * C ^ 2 - e ^ 2) * τ : ℝ) : ℂ))
/-- Unfolding equation for `manakovBrightPaper`. -/
theorem manakovBrightPaper_def (C e E a₃ b₃ ξ τ : ℝ) :
    manakovBrightPaper C e E a₃ b₃ ξ τ = (-4 * (C : ℂ) ^ 2 * ((a₃ : ℂ) + I * (b₃ : ℂ))) *
      ((Real.cosh (C * (ξ - 2 * e * τ) + E))⁻¹ : ℂ) *
      Complex.exp (I * ((e * ξ + (3 * C ^ 2 - e ^ 2) * τ : ℝ) : ℂ)) := by rfl

/-- Repaired bright wavefunction component with normalized prefactor
`-(√2 * C / √(a₃ ^ 2 + b₃ ^ 2)) * (a₃ + i * b₃)`. -/
noncomputable def manakovBright (C e E a₃ b₃ ξ τ : ℝ) : ℂ :=
  (-((Real.sqrt 2 * C / Real.sqrt (a₃ ^ 2 + b₃ ^ 2) : ℝ) : ℂ) * ((a₃ : ℂ) + I * (b₃ : ℂ))) *
    ((Real.cosh (C * (ξ - 2 * e * τ) + E))⁻¹ : ℂ) *
    Complex.exp (I * ((e * ξ + (3 * C ^ 2 - e ^ 2) * τ : ℝ) : ℂ))
/-- Unfolding equation for `manakovBright`. -/
theorem manakovBright_def (C e E a₃ b₃ ξ τ : ℝ) :
    manakovBright C e E a₃ b₃ ξ τ =
      (-((Real.sqrt 2 * C / Real.sqrt (a₃ ^ 2 + b₃ ^ 2) : ℝ) : ℂ) * ((a₃ : ℂ) + I * (b₃ : ℂ))) *
        ((Real.cosh (C * (ξ - 2 * e * τ) + E))⁻¹ : ℂ) *
        Complex.exp (I * ((e * ξ + (3 * C ^ 2 - e ^ 2) * τ : ℝ) : ℂ)) := by rfl

private noncomputable def brightGen (C e E : ℝ) (α : ℂ) (ξ τ : ℝ) : ℂ :=
  α * (((Real.cosh (C * (ξ - 2 * e * τ) + E))⁻¹ : ℝ) : ℂ) *
    Complex.exp (I * ((e * ξ + (3 * C ^ 2 - e ^ 2) * τ : ℝ) : ℂ))
private lemma contDiff_brightGen (C e E : ℝ) (α : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (brightGen C e E α)) :=
  contDiff_travelingWave (Real.contDiff_cosh.inv fun _ ↦ (Real.cosh_pos _).ne')
    C e E (3 * C ^ 2 - e ^ 2) α

/-- Joint `C^∞` smoothness of `manakovDark C e E` on `ℝ × ℝ`. -/
theorem contDiff_manakovDark (C e E : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (manakovDark C e E)) :=
  contDiff_travelingWave Real.contDiff_tanh C e E (2 * C ^ 2 - e ^ 2) (C : ℂ)
/-- Joint `C^∞` smoothness of `manakovBright C e E a₃ b₃` on `ℝ × ℝ`. -/
theorem contDiff_manakovBright (C e E a₃ b₃ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (manakovBright C e E a₃ b₃)) := by
  have heq : manakovBright C e E a₃ b₃ = brightGen C e E
      (-((Real.sqrt 2 * C / Real.sqrt (a₃ ^ 2 + b₃ ^ 2) : ℝ) : ℂ) * ((a₃ : ℂ) + I * (b₃ : ℂ))) :=
    funext fun _ ↦ funext fun _ ↦ by simp [manakovBright, brightGen]
  exact heq ▸ contDiff_brightGen C e E _

private lemma manakov_darkBrightGen_residuals (C e E : ℝ) (α : ℂ) (ξ τ : ℝ) :
    let ζ : ℝ := C * (ξ - 2 * e * τ) + E; let T : ℝ := Real.tanh ζ; let S : ℝ := (Real.cosh ζ)⁻¹
    let χ := manakovDark C e E; let φ := brightGen C e E α; let N := ‖φ ξ τ‖ ^ 2 + ‖χ ξ τ‖ ^ 2
    manakovLHS χ N ξ τ = ((2 * C * T * S ^ 2 * (‖α‖ ^ 2 - 2 * C ^ 2) : ℝ) : ℂ) *
        Complex.exp (I * ((e * ξ + (2 * C ^ 2 - e ^ 2) * τ : ℝ) : ℂ)) ∧
      manakovLHS φ N ξ τ = α * ((2 * (‖α‖ ^ 2 - 2 * C ^ 2) * S ^ 3 : ℝ) : ℂ) *
        Complex.exp (I * ((e * ξ + (3 * C ^ 2 - e ^ 2) * τ : ℝ) : ℂ)) := by
  intro ζ T S χ φ N
  have hTS : 1 - T ^ 2 = S ^ 2 := by
    dsimp only [T, S]; rw [Real.one_sub_tanh_sq ζ, one_div, inv_pow]
  have hN : N = ‖α‖ ^ 2 * S ^ 2 + C ^ 2 * T ^ 2 := by
    simp only [N, χ, φ, manakovDark, brightGen, ζ, T, S, norm_mul,
      Complex.norm_exp_I_mul_ofReal, mul_one, mul_pow, sq_norm_ofReal]
  have ht₁ : ∀ x, HasDerivAt Real.tanh (((Real.cosh x)⁻¹) ^ 2) x := fun x ↦
    (Real.hasDerivAt_tanh x).congr_deriv (by ring)
  have ht₂ : ∀ x, HasDerivAt (fun y ↦ ((Real.cosh y)⁻¹) ^ 2)
      (-2 * Real.tanh x * ((Real.cosh x)⁻¹) ^ 2) x := fun x ↦
    ((Real.hasDerivAt_inv_cosh x).pow 2).congr_deriv (by push_cast; ring)
  have hs₂ : ∀ x, HasDerivAt (fun y ↦ -Real.tanh y * (Real.cosh y)⁻¹)
      ((Real.tanh x) ^ 2 * (Real.cosh x)⁻¹ - ((Real.cosh x)⁻¹) ^ 3) x := fun x ↦ by
    change HasDerivAt ((-Real.tanh) * fun y ↦ (Real.cosh y)⁻¹) _ x
    exact (((ht₁ x).neg).mul (Real.hasDerivAt_inv_cosh x)).congr_deriv
      (by simp only [Pi.neg_apply]; ring)
  have h1 : manakovLHS χ N ξ τ = _ :=
    traveling_wave_lhs ht₁ ht₂ C e E (2 * C ^ 2 - e ^ 2) N (C : ℂ) ξ τ
  have h2 : manakovLHS φ N ξ τ = _ :=
    traveling_wave_lhs Real.hasDerivAt_inv_cosh hs₂ C e E (3 * C ^ 2 - e ^ 2) N α ξ τ
  refine ⟨?_, ?_⟩
  · have hscal : C * (C ^ 2 * (-2 * T * S ^ 2) + (2 * N - (2 * C ^ 2 - e ^ 2) - e ^ 2) * T) =
        2 * C * T * S ^ 2 * (‖α‖ ^ 2 - 2 * C ^ 2) := by
      rw [hN]; linear_combination (-2 * C ^ 3 * T) * hTS
    rw [h1, ← Complex.ofReal_mul]; dsimp only [ζ, T, S] at hscal; rw [hscal]
  · have hscal : C ^ 2 * (T ^ 2 * S - S ^ 3) + (2 * N - (3 * C ^ 2 - e ^ 2) - e ^ 2) * S =
        2 * (‖α‖ ^ 2 - 2 * C ^ 2) * S ^ 3 := by
      rw [hN]; linear_combination (-3 * C ^ 2 * S) * hTS
    rw [h2]; dsimp only [ζ, T, S] at hscal; rw [hscal]

/-- For `(a₃, b₃)` with `a₃ ^ 2 + b₃ ^ 2 ≠ 0` and any `C, e, E`, the dark-bright pair
`(manakovDark C e E, manakovBright C e E a₃ b₃)` solves the focusing Manakov system everywhere. -/
theorem solvesManakov1D_darkBright {C e E a₃ b₃ : ℝ} (hab : a₃ ^ 2 + b₃ ^ 2 ≠ 0) (ξ τ : ℝ) :
    SolvesManakov1D (manakovDark C e E) (manakovBright C e E a₃ b₃) ξ τ := by
  rw [solvesManakov1D_iff]
  have hd_χ := differentiable_of_contDiff_uncurry (contDiff_manakovDark C e E) ξ τ
  have hd_φ := differentiable_of_contDiff_uncurry (contDiff_manakovBright C e E a₃ b₃) ξ τ
  set α : ℂ := -((Real.sqrt 2 * C / Real.sqrt (a₃ ^ 2 + b₃ ^ 2) : ℝ) : ℂ) *
    ((a₃ : ℂ) + I * (b₃ : ℂ))
  have hab_pos : 0 < a₃ ^ 2 + b₃ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
  have hα : ‖α‖ ^ 2 = 2 * C ^ 2 := by
    dsimp [α]; rw [norm_mul, norm_neg, mul_pow, sq_norm_ofReal, sq_norm_ofReal_add_I_mul, div_pow,
      mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hab_pos.le, div_mul_cancel₀ _ hab]
  have hres := manakov_darkBrightGen_residuals C e E α ξ τ; dsimp only [manakovLHS] at hres
  have heq : manakovBright C e E a₃ b₃ = brightGen C e E α :=
    funext fun _ ↦ funext fun _ ↦ by simp [manakovBright, brightGen, α]
  refine ⟨hd_χ.1, hd_χ.2, hd_φ.1, hd_φ.2, ?_, ?_⟩ <;> [rw [heq, hres.1, hα]; rw [heq, hres.2, hα]]
    <;> simp

/-- Specialization of `solvesManakov1D_darkBright` to `E = manakovDarkBrightShift C a₃ b₃`. -/
theorem solvesManakov1D_darkBright_shift {C e a₃ b₃ : ℝ} (hab : a₃ ^ 2 + b₃ ^ 2 ≠ 0) (ξ τ : ℝ) :
    SolvesManakov1D (manakovDark C e (manakovDarkBrightShift C a₃ b₃))
      (manakovBright C e (manakovDarkBrightShift C a₃ b₃) a₃ b₃) ξ τ :=
  solvesManakov1D_darkBright hab ξ τ

/-- Exact characterization of when `(manakovDark C e E, manakovBrightPaper C e E a₃ b₃)` solves
the focusing Manakov system at `(ξ, τ)` for `(a₃, b₃) ≠ (0, 0)`: it holds if and only if
`C = 0 ∨ 8 * C ^ 2 * (a₃ ^ 2 + b₃ ^ 2) = 1`. -/
theorem solvesManakov1D_darkBrightPaper_iff {C e E a₃ b₃ : ℝ} (hab : a₃ ^ 2 + b₃ ^ 2 ≠ 0)
    (ξ τ : ℝ) :
    SolvesManakov1D (manakovDark C e E) (manakovBrightPaper C e E a₃ b₃) ξ τ ↔
      C = 0 ∨ 8 * C ^ 2 * (a₃ ^ 2 + b₃ ^ 2) = 1 := by
  rw [solvesManakov1D_iff]
  set α : ℂ := -4 * (C : ℂ) ^ 2 * ((a₃ : ℂ) + I * (b₃ : ℂ))
  have heq : manakovBrightPaper C e E a₃ b₃ = brightGen C e E α :=
    funext fun _ ↦ funext fun _ ↦ by simp [manakovBrightPaper, brightGen, α]
  have hd_χ := differentiable_of_contDiff_uncurry (contDiff_manakovDark C e E) ξ τ
  have hd_φ := differentiable_of_contDiff_uncurry (contDiff_brightGen C e E α) ξ τ
  have hα_norm : ‖α‖ ^ 2 = 16 * C ^ 4 * (a₃ ^ 2 + b₃ ^ 2) := by
    rw [show α = ((-4 * C ^ 2 : ℝ) : ℂ) * ((a₃ : ℂ) + I * (b₃ : ℂ)) by dsimp [α]; push_cast; ring,
      norm_mul, mul_pow, sq_norm_ofReal, sq_norm_ofReal_add_I_mul]; ring
  have hab_c : (a₃ : ℂ) + I * (b₃ : ℂ) ≠ 0 := fun h0 ↦
    hab (by rw [← sq_norm_ofReal_add_I_mul, h0, norm_zero, sq, mul_zero])
  have hres := manakov_darkBrightGen_residuals C e E α ξ τ; dsimp only [manakovLHS] at hres
  rw [heq, hres.1, hres.2]; constructor
  · rintro ⟨_, _, _, _, _, h2⟩
    have hS_ne : (Real.cosh (C * (ξ - 2 * e * τ) + E))⁻¹ ≠ 0 := inv_ne_zero (Real.cosh_pos _).ne'
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (Complex.exp_ne_zero _)) with
      hα0 | hdiff0
    · exact Or.inl (Complex.ofReal_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp ((mul_eq_zero.mp hα0).resolve_right hab_c)).resolve_left (by norm_num))))
    · have hnorm_eq := (mul_eq_zero.mp (Complex.ofReal_eq_zero.mp hdiff0)).resolve_right
        (pow_ne_zero 3 hS_ne)
      rw [hα_norm] at hnorm_eq
      have hfac : C ^ 2 * (8 * C ^ 2 * (a₃ ^ 2 + b₃ ^ 2) - 1) = 0 := by linarith
      exact (mul_eq_zero.mp hfac).imp sq_eq_zero_iff.mp (fun h8 ↦ by linarith)
  · intro hcond; refine ⟨hd_χ.1, hd_χ.2, hd_φ.1, hd_φ.2, ?_, ?_⟩ <;>
    · rcases hcond with rfl | h8
      · simp [α]
      · have hdiff : ‖α‖ ^ 2 - 2 * C ^ 2 = 0 := by rw [hα_norm]; nlinarith
        simp [hdiff]

/-- Concrete counterexample showing that for `C = 1, e = -1, a₃ = 1, b₃ = 1`, the literal pair
`(manakovDark, manakovBrightPaper)` fails to solve `SolvesManakov1D` at `(ξ, τ) = (0, 0)`. -/
theorem not_solvesManakov1D_darkBrightPaper_fig5 :
    manakovDarkBrightShift 1 1 1 = 0 ∧ 0 < (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 ∧ (1 : ℝ) ≠ 0 ∧
      ¬ SolvesManakov1D (manakovDark 1 (-1) (manakovDarkBrightShift 1 1 1))
          (manakovBrightPaper 1 (-1) (manakovDarkBrightShift 1 1 1) 1 1) 0 0 := by
  refine ⟨by rw [manakovDarkBrightShift_def]; norm_num, by norm_num, one_ne_zero, ?_⟩
  rw [solvesManakov1D_darkBrightPaper_iff (by norm_num : (1 : ℝ) ^ 2 + 1 ^ 2 ≠ 0) 0 0]; norm_num

/-! ### Private Hirota Bilinear Envelope Reduction for Rogue Waves -/

private structure Poly4 where
  c₀ : ℝ
  c₁ : ℝ
  c₂ : ℝ
  c₃ : ℝ
  c₄ : ℝ
private def Poly4.eval (p : Poly4) (u : ℝ) : ℝ :=
  p.c₀ + p.c₁ * u + p.c₂ * u ^ 2 + p.c₃ * u ^ 3 + p.c₄ * u ^ 4
private def Poly4.du (p : Poly4) : Poly4 := ⟨p.c₁, 2 * p.c₂, 3 * p.c₃, 4 * p.c₄, 0⟩
private def z4 : Poly4 := ⟨0, 0, 0, 0, 0⟩
private lemma Poly4.hasDerivAt_eval (p : Poly4) (x : ℝ) : HasDerivAt p.eval (p.du.eval x) x := by
  have h := ((((hasDerivAt_id x).const_mul p.c₁).add_const p.c₀).add
    (((hasDerivAt_id x).pow 2).const_mul p.c₂)).add
    (((hasDerivAt_id x).pow 3).const_mul p.c₃) |>.add (((hasDerivAt_id x).pow 4).const_mul p.c₄)
  have heq : p.eval = ((fun y ↦ p.c₁ * id y + p.c₀) + fun y ↦ p.c₂ * (id ^ 2) y) +
      (fun y ↦ p.c₃ * (id ^ 3) y) + fun y ↦ p.c₄ * (id ^ 4) y :=
    funext fun _ ↦ by simp only [Poly4.eval, Pi.add_apply, Pi.pow_apply, id_eq]; ring
  exact heq ▸ h.congr_deriv (by simp only [Poly4.du, Poly4.eval, id_eq]; push_cast; ring)
private lemma Poly4.contDiff_eval (p : Poly4) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ p.eval (f x)) :=
  ((((contDiff_const.add (contDiff_const.mul hf)).add (contDiff_const.mul (hf.pow 2))).add
    (contDiff_const.mul (hf.pow 3))).add (contDiff_const.mul (hf.pow 4)))

private structure BivarPoly4 where
  q₀ : Poly4
  q₁ : Poly4
  q₂ : Poly4
  q₃ : Poly4
  q₄ : Poly4
private def BivarPoly4.eval (P : BivarPoly4) (u v : ℝ) : ℝ :=
  P.q₀.eval u + P.q₁.eval u * v + P.q₂.eval u * v ^ 2 + P.q₃.eval u * v ^ 3 + P.q₄.eval u * v ^ 4
private def BivarPoly4.du (P : BivarPoly4) : BivarPoly4 :=
  ⟨P.q₀.du, P.q₁.du, P.q₂.du, P.q₃.du, P.q₄.du⟩
private def BivarPoly4.evalDv (P : BivarPoly4) (u v : ℝ) : ℝ :=
  P.q₁.eval u + 2 * P.q₂.eval u * v + 3 * P.q₃.eval u * v ^ 2 + 4 * P.q₄.eval u * v ^ 3
private lemma BivarPoly4.contDiff_comp (P : BivarPoly4) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (hg : ContDiff ℝ n g) : ContDiff ℝ n (fun x ↦ P.eval (f x) (g x)) :=
  ((((P.q₀.contDiff_eval hf).add ((P.q₁.contDiff_eval hf).mul hg)).add
    ((P.q₂.contDiff_eval hf).mul (hg.pow 2))).add
    ((P.q₃.contDiff_eval hf).mul (hg.pow 3))).add ((P.q₄.contDiff_eval hf).mul (hg.pow 4))
private lemma BivarPoly4.hasDerivAt_comp (P : BivarPoly4) {u v : ℝ → ℝ} {u' v' t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ P.eval (u s) (v s))
      (P.du.eval (u t) (v t) * u' + P.evalDv (u t) (v t) * v') t :=
  ((((((P.q₀.hasDerivAt_eval (u t)).comp t hu).add
    (((P.q₁.hasDerivAt_eval (u t)).comp t hu).mul hv)).add
    (((P.q₂.hasDerivAt_eval (u t)).comp t hu).mul (hv.pow 2))).add
    (((P.q₃.hasDerivAt_eval (u t)).comp t hu).mul (hv.pow 3))).add
    (((P.q₄.hasDerivAt_eval (u t)).comp t hu).mul (hv.pow 4))).congr_deriv (by
      simp only [BivarPoly4.du, BivarPoly4.eval, BivarPoly4.evalDv, Function.comp_apply,
        Pi.pow_apply]
      push_cast; ring)

private noncomputable def hirotaWave (D G H : BivarPoly4) (A q d sgn ξ τ : ℝ) : ℂ :=
  (A : ℂ) * ((-1 : ℂ) + I * ((sgn * Real.sqrt 3 : ℝ) : ℂ) +
    ((G.eval (A * (ξ + 6 * q * τ)) (A ^ 2 * τ) : ℂ) +
        I * (H.eval (A * (ξ + 6 * q * τ)) (A ^ 2 * τ) : ℂ)) *
      (((D.eval (A * (ξ + 6 * q * τ)) (A ^ 2 * τ))⁻¹ : ℝ) : ℂ)) *
    Complex.exp (I * ((d * ξ + (16 * A ^ 2 - d ^ 2) * τ : ℝ) : ℂ))
private noncomputable def hirotaRe (D G H : BivarPoly4) (sgn u v : ℝ) : ℝ :=
  -(H.evalDv u v * D.eval u v - H.eval u v * D.evalDv u v) -
    sgn * 2 * (H.du.eval u v * D.eval u v - H.eval u v * D.du.eval u v) +
    (G.du.du.eval u v * D.eval u v + G.eval u v * D.du.du.eval u v -
      2 * G.du.eval u v * D.du.eval u v) -
    2 * (D.eval u v * D.du.du.eval u v - (D.du.eval u v) ^ 2)
private noncomputable def hirotaIm (D G H : BivarPoly4) (sgn u v : ℝ) : ℝ :=
  (G.evalDv u v * D.eval u v - G.eval u v * D.evalDv u v) +
    sgn * 2 * (G.du.eval u v * D.eval u v - G.eval u v * D.du.eval u v) +
    (H.du.du.eval u v * D.eval u v + H.eval u v * D.du.du.eval u v -
      2 * H.du.eval u v * D.du.eval u v) +
    2 * sgn * Real.sqrt 3 * (D.eval u v * D.du.du.eval u v - (D.du.eval u v) ^ 2)

private lemma contDiff_hirotaWave (D G H : BivarPoly4) (hD : ∀ u v, D.eval u v ≠ 0)
    (A q d sgn : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (hirotaWave D G H A q d sgn)) := by
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ A * (p.1 + 6 * q * p.2)) :=
    contDiff_const.mul (contDiff_fst.add (contDiff_const.mul contDiff_snd))
  have hv : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ A ^ 2 * p.2) := contDiff_const.mul contDiff_snd
  have hnum := (contDiff_ofReal_comp (G.contDiff_comp hu hv)).add
    ((contDiff_const (c := I)).mul (contDiff_ofReal_comp (H.contDiff_comp hu hv)))
  have hinv := contDiff_ofReal_comp (ContDiff.inv (D.contDiff_comp hu hv) fun _ ↦ hD _ _)
  exact ((contDiff_const (c := (A : ℂ))).mul ((contDiff_const
    (c := (-1 : ℂ) + I * ((sgn * Real.sqrt 3 : ℝ) : ℂ))).add (hnum.mul hinv))).mul
    (contDiff_exp_I_ofReal ((contDiff_const.mul contDiff_fst).add
      (contDiff_const.mul contDiff_snd)))
private lemma hasDerivAt_complex_quot {r m d : ℝ → ℝ} {r' m' d' t : ℝ}
    (hr : HasDerivAt r r' t) (hm : HasDerivAt m m' t) (hd : HasDerivAt d d' t) (hd0 : d t ≠ 0) :
    HasDerivAt (fun s ↦ ((r s : ℂ) + I * (m s : ℂ)) * (((d s)⁻¹ : ℝ) : ℂ))
      ((((r' * d t - r t * d' : ℝ) : ℂ) + I * ((m' * d t - m t * d' : ℝ) : ℂ)) *
        (((d t ^ 2)⁻¹ : ℝ) : ℂ)) t := by
  have h := (((ofReal_hasDerivAt hr).add ((ofReal_hasDerivAt hm).const_mul I)).div
    (ofReal_hasDerivAt hd) (Complex.ofReal_ne_zero.mpr hd0))
  have heq : (fun s ↦ ((r s : ℂ) + I * (m s : ℂ)) * (((d s)⁻¹ : ℝ) : ℂ)) =
      (((fun y ↦ (r y : ℂ)) + fun y ↦ I * (m y : ℂ)) / fun y ↦ (d y : ℂ)) :=
    funext fun _ ↦ by simp [div_eq_mul_inv]
  rw [heq]; exact h.congr_deriv (by
    simp only [Pi.add_apply, div_eq_mul_inv, ofReal_inv, ofReal_pow]; push_cast; ring)

private lemma manakov_component_of_hirota (D G H : BivarPoly4) (hD : ∀ u v, D.eval u v ≠ 0)
    (A q d sgn ξ τ : ℝ) (hd_rel : 6 * q + 2 * d = 2 * sgn * A) {N : ℝ}
    (hN : let u₀ := A * (ξ + 6 * q * τ); let v₀ := A ^ 2 * τ
      N = A ^ 2 * (8 * (D.eval u₀ v₀) ^ 2 + D.eval u₀ v₀ * D.du.du.eval u₀ v₀ -
        (D.du.eval u₀ v₀) ^ 2) / (D.eval u₀ v₀) ^ 2)
    (hRe : hirotaRe D G H sgn (A * (ξ + 6 * q * τ)) (A ^ 2 * τ) = 0)
    (hIm : hirotaIm D G H sgn (A * (ξ + 6 * q * τ)) (A ^ 2 * τ) = 0) :
    manakovLHS (hirotaWave D G H A q d sgn) N ξ τ = 0 := by
  dsimp only [manakovLHS]; dsimp only [hirotaRe] at hRe; dsimp only [hirotaIm] at hIm
  dsimp only at hN; let ψ := hirotaWave D G H A q d sgn; let u (y : ℝ) : ℝ := A * (y + 6 * q * τ)
  set u₀ : ℝ := A * (ξ + 6 * q * τ) with hu₀; set v₀ : ℝ := A ^ 2 * τ with hv₀
  set Dv : ℝ := D.eval u₀ v₀ with hDv_def; set Du : ℝ := D.du.eval u₀ v₀ with hDu_def
  set Duu : ℝ := D.du.du.eval u₀ v₀; set Dvv : ℝ := D.evalDv u₀ v₀ with hDvv_def
  set Gv : ℝ := G.eval u₀ v₀ with hGv_def; set Gu : ℝ := G.du.eval u₀ v₀ with hGu_def
  set Guu : ℝ := G.du.du.eval u₀ v₀; set Gvv : ℝ := G.evalDv u₀ v₀ with hGvv_def
  set Hv : ℝ := H.eval u₀ v₀ with hHv_def; set Hu : ℝ := H.du.eval u₀ v₀ with hHu_def
  set Huu : ℝ := H.du.du.eval u₀ v₀; set Hvv : ℝ := H.evalDv u₀ v₀ with hHvv_def
  set c_bg : ℂ := (-1 : ℂ) + I * ((sgn * Real.sqrt 3 : ℝ) : ℂ)
  have hDv_ne : Dv ≠ 0 := hD u₀ v₀; have hDv_c : (Dv : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDv_ne
  have hu_σ := hasDerivAt_affine (fun σ ↦ A * (ξ + 6 * q * σ)) (6 * A * q) (A * ξ) τ
    fun _ ↦ by ring
  have hv_σ := hasDerivAt_affine (fun σ ↦ A ^ 2 * σ) (A ^ 2) 0 τ fun _ ↦ by ring
  have hfun_σ : (fun σ ↦ ψ ξ σ) = fun σ ↦
      ((A : ℂ) * (c_bg + ((G.eval (A * (ξ + 6 * q * σ)) (A ^ 2 * σ) : ℂ) +
        I * (H.eval (A * (ξ + 6 * q * σ)) (A ^ 2 * σ) : ℂ)) *
        (((D.eval (A * (ξ + 6 * q * σ)) (A ^ 2 * σ))⁻¹ : ℝ) : ℂ))) *
        expPhase (16 * A ^ 2 - d ^ 2) (d * ξ) σ := by
    ext σ; simp only [ψ, hirotaWave, expPhase, c_bg]; congr 2; push_cast; ring
  have hquot_σ := ((hasDerivAt_complex_quot (G.hasDerivAt_comp hu_σ hv_σ)
    (H.hasDerivAt_comp hu_σ hv_σ) (D.hasDerivAt_comp hu_σ hv_σ) hDv_ne).const_add c_bg).const_mul
    (A : ℂ)
  have hu_y := fun y : ℝ ↦ hasDerivAt_affine u A (6 * A * q * τ) y fun _ ↦ by dsimp [u]; ring
  have hv_y := fun y : ℝ ↦ hasDerivAt_const y v₀
  let w₁ (y : ℝ) : ℂ := (A : ℂ) ^ 2 *
    ((((G.du.eval (u y) v₀ * D.eval (u y) v₀ - G.eval (u y) v₀ * D.du.eval (u y) v₀ : ℝ) : ℂ) +
      I * ((H.du.eval (u y) v₀ * D.eval (u y) v₀ -
        H.eval (u y) v₀ * D.du.eval (u y) v₀ : ℝ) : ℂ)) * (((D.eval (u y) v₀ ^ 2)⁻¹ : ℝ) : ℂ))
  have hw₁ : ∀ y, HasDerivAt (fun z ↦ (A : ℂ) * (c_bg + ((G.eval (u z) v₀ : ℂ) +
      I * (H.eval (u z) v₀ : ℂ)) * (((D.eval (u z) v₀)⁻¹ : ℝ) : ℂ))) (w₁ y) y := fun y ↦
    (((hasDerivAt_complex_quot (G.hasDerivAt_comp (hu_y y) (hv_y y))
      (H.hasDerivAt_comp (hu_y y) (hv_y y)) (D.hasDerivAt_comp (hu_y y) (hv_y y))
      (hD _ _)).const_add c_bg).const_mul (A : ℂ)).congr_deriv (by dsimp [w₁]; push_cast; ring)
  have hD1 := D.hasDerivAt_comp (hu_y ξ) (hv_y ξ)
  have hNG := ((G.du.hasDerivAt_comp (hu_y ξ) (hv_y ξ)).mul hD1).sub
    ((G.hasDerivAt_comp (hu_y ξ) (hv_y ξ)).mul (D.du.hasDerivAt_comp (hu_y ξ) (hv_y ξ)))
  have hNH := ((H.du.hasDerivAt_comp (hu_y ξ) (hv_y ξ)).mul hD1).sub
    ((H.hasDerivAt_comp (hu_y ξ) (hv_y ξ)).mul (D.du.hasDerivAt_comp (hu_y ξ) (hv_y ξ)))
  have hw₂_raw := ((hasDerivAt_complex_quot hNG hNH (hD1.pow 2)
    (pow_ne_zero 2 hDv_ne)).const_mul ((A : ℂ) ^ 2)).congr_deriv (show _ = (A : ℂ) ^ 3 *
      ((((Guu * Dv ^ 2 - Gv * Dv * Duu - 2 * Gu * Dv * Du + 2 * Gv * Du ^ 2 : ℝ) : ℂ) +
        I * ((Huu * Dv ^ 2 - Hv * Dv * Duu - 2 * Hu * Dv * Du + 2 * Hv * Du ^ 2 : ℝ) : ℂ)) /
        (Dv : ℂ) ^ 3) by
    dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, u]
    simp only [← hu₀, Dv, Du, Duu, Gv, Gu, Guu, Hv, Hu, Huu, inv_eq_one_div]
    push_cast; field_simp [show (D.eval u₀ v₀ : ℂ) ≠ 0 from hDv_c]; ring)
  have hw₂ : HasDerivAt w₁ ((A : ℂ) ^ 3 *
      ((((Guu * Dv ^ 2 - Gv * Dv * Duu - 2 * Gu * Dv * Du + 2 * Gv * Du ^ 2 : ℝ) : ℂ) +
        I * ((Huu * Dv ^ 2 - Hv * Dv * Duu - 2 * Hu * Dv * Du + 2 * Hv * Du ^ 2 : ℝ) : ℂ)) /
        (Dv : ℂ) ^ 3)) ξ := hw₂_raw
  have hfun_y : (fun z ↦ ψ z τ) = fun z ↦
      ((A : ℂ) * (c_bg + ((G.eval (u z) v₀ : ℂ) +
        I * (H.eval (u z) v₀ : ℂ)) * (((D.eval (u z) v₀)⁻¹ : ℝ) : ℂ))) *
        expPhase d ((16 * A ^ 2 - d ^ 2) * τ) z := by
    ext z; simp only [ψ, hirotaWave, expPhase, c_bg, u, ← hv₀]
  have hexp : expPhase d ((16 * A ^ 2 - d ^ 2) * τ) ξ =
      expPhase (16 * A ^ 2 - d ^ 2) (d * ξ) τ := by
    simp only [expPhase]; congr 2; push_cast; ring
  have hψ_val : ψ ξ τ = (A : ℂ) * (c_bg + ((Gv : ℂ) + I * (Hv : ℂ)) / (Dv : ℂ)) *
      expPhase (16 * A ^ 2 - d ^ 2) (d * ξ) τ := by
    simp only [ψ, hirotaWave, expPhase, ← hu₀, ← hv₀, Gv, Hv, Dv, c_bg,
      div_eq_mul_inv, ofReal_inv]; congr 2; push_cast; ring
  change I * deriv (fun σ ↦ ψ ξ σ) τ + deriv (fun y ↦ deriv (fun z ↦ ψ z τ) y) ξ +
    ((2 * N : ℝ) : ℂ) * ψ ξ τ = 0
  rw [hfun_σ, (hasDerivAt_mul_expPhase (16 * A ^ 2 - d ^ 2) (d * ξ) hquot_σ).deriv, hfun_y,
    (hasDerivAt_deriv_mul_expPhase d ((16 * A ^ 2 - d ^ 2) * τ) hw₁ hw₂).deriv, hexp, hN,
    hψ_val]
  set E_ph : ℂ := expPhase (16 * A ^ 2 - d ^ 2) (d * ξ) τ
  simp only [w₁, u, ← hu₀, ← hv₀, ← hDv_def, ← hDu_def, ← hDvv_def, ← hGv_def, ← hGu_def,
    ← hGvv_def, ← hHv_def, ← hHu_def, ← hHvv_def, c_bg]
  have h6q : (6 : ℂ) * q + 2 * d = 2 * sgn * A := by exact_mod_cast hd_rel
  have hRe_c : (-(Hvv * Dv - Hv * Dvv) - sgn * 2 * (Hu * Dv - Hv * Du) +
      (Guu * Dv + Gv * Duu - 2 * Gu * Du) - 2 * (Dv * Duu - Du ^ 2) : ℂ) = 0 := by
    exact_mod_cast hRe
  have hIm_c : (Gvv * Dv - Gv * Dvv + sgn * 2 * (Gu * Dv - Gv * Du) +
      (Huu * Dv + Hv * Duu - 2 * Hu * Du) + 2 * sgn * Real.sqrt 3 * (Dv * Duu - Du ^ 2) : ℂ) =
      0 := by exact_mod_cast hIm
  push_cast; simp only [inv_eq_one_div]; field_simp [hDv_c]
  linear_combination
    ((A : ℂ) ^ 3 * E_ph * Dv) * hRe_c +
    (I * (A : ℂ) ^ 3 * E_ph * Dv) * hIm_c +
    ((A : ℂ) ^ 2 * E_ph * Dv * (-(Hu * Dv - Hv * Du) + I * (Gu * Dv - Gv * Du))) * h6q +
    ((A : ℂ) * E_ph *
      ((((6 * (A : ℂ) * q * Hu + A ^ 2 * Hvv) * Dv - Hv * (6 * A * q * Du + A ^ 2 * Dvv)) +
        (16 * (A : ℂ) ^ 2 - d ^ 2) * ((-1 + I * sgn * Real.sqrt 3) * Dv + Gv + I * Hv) *
          Dv) * Dv + 2 * (d : ℂ) * A * (Hu * Dv - Hv * Du) * Dv)) * Complex.I_sq

private lemma solvesManakov1D_of_hirota (D G₁ H₁ G₂ H₂ : BivarPoly4)
    (hD : ∀ u v, D.eval u v ≠ 0) (d₂ q : ℝ)
    (hNorm : ∀ u v,
      (-D.eval u v + G₁.eval u v) ^ 2 + (-Real.sqrt 3 * D.eval u v + H₁.eval u v) ^ 2 +
        (-D.eval u v + G₂.eval u v) ^ 2 + (Real.sqrt 3 * D.eval u v + H₂.eval u v) ^ 2 =
        8 * (D.eval u v) ^ 2 + D.eval u v * D.du.du.eval u v - (D.du.eval u v) ^ 2)
    (h₁ : ∀ u v, hirotaRe D G₁ H₁ (-1) u v = 0 ∧ hirotaIm D G₁ H₁ (-1) u v = 0)
    (h₂ : ∀ u v, hirotaRe D G₂ H₂ 1 u v = 0 ∧ hirotaIm D G₂ H₂ 1 u v = 0) (ξ τ : ℝ) :
    let A := d₂ + 3 * q; let d₁ := d₂ - 2 * A
    SolvesManakov1D (hirotaWave D G₁ H₁ A q d₁ (-1)) (hirotaWave D G₂ H₂ A q d₂ 1) ξ τ := by
  intro A d₁; rw [solvesManakov1D_iff]
  have hd_χ := differentiable_of_contDiff_uncurry (contDiff_hirotaWave D G₁ H₁ hD A q d₁ (-1)) ξ τ
  have hd_φ := differentiable_of_contDiff_uncurry (contDiff_hirotaWave D G₂ H₂ hD A q d₂ 1) ξ τ
  set u₀ : ℝ := A * (ξ + 6 * q * τ) with hu₀; set v₀ : ℝ := A ^ 2 * τ with hv₀
  have hnorm_eq : ‖hirotaWave D G₂ H₂ A q d₂ 1 ξ τ‖ ^ 2 +
      ‖hirotaWave D G₁ H₁ A q d₁ (-1) ξ τ‖ ^ 2 =
      A ^ 2 * (8 * (D.eval u₀ v₀) ^ 2 + D.eval u₀ v₀ * D.du.du.eval u₀ v₀ -
        (D.du.eval u₀ v₀) ^ 2) / (D.eval u₀ v₀) ^ 2 := by
    have hd_c : (D.eval u₀ v₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hD u₀ v₀)
    have hc (sgn g h : ℝ) : ((-1 : ℂ) + I * ((sgn * Real.sqrt 3 : ℝ) : ℂ) +
        ((g : ℂ) + I * (h : ℂ)) * (((D.eval u₀ v₀)⁻¹ : ℝ) : ℂ)) =
        (((-D.eval u₀ v₀ + g : ℝ) : ℂ) +
          I * ((sgn * Real.sqrt 3 * D.eval u₀ v₀ + h : ℝ) : ℂ)) / (D.eval u₀ v₀ : ℂ) := by
      simp only [ofReal_inv]; field_simp [hd_c]; push_cast; ring
    simp only [hirotaWave, ← hu₀, ← hv₀]; rw [hc (-1), hc 1]
    simp only [one_mul, neg_one_mul, norm_mul, norm_div, Complex.norm_exp_I_mul_ofReal, mul_one,
      mul_pow, div_pow, sq_norm_ofReal, sq_norm_ofReal_add_I_mul]
    rw [← hNorm u₀ v₀]; ring
  exact ⟨hd_χ.1, hd_χ.2, hd_φ.1, hd_φ.2,
    manakov_component_of_hirota D G₁ H₁ hD A q d₁ (-1) ξ τ (by dsimp [A, d₁]; ring)
      hnorm_eq (h₁ u₀ v₀).1 (h₁ u₀ v₀).2,
    manakov_component_of_hirota D G₂ H₂ hD A q d₂ 1 ξ τ (by dsimp [A]; ring)
      hnorm_eq (h₂ u₀ v₀).1 (h₂ u₀ v₀).2⟩

/-! ### Rogue Wave Solutions of Type I -/

/-- Real polynomial denominator `12 * A ^ 2 * B ^ 2 + 8 * A * B * √3 + 144 * τ ^ 2 * A ^ 4 + 5`
for the type I rogue wave of the focusing Manakov system. -/
noncomputable def rogueWaveIDenom (A B τ : ℝ) : ℝ :=
  12 * A ^ 2 * B ^ 2 + 8 * A * B * Real.sqrt 3 + 144 * τ ^ 2 * A ^ 4 + 5
/-- Unfolding equation for `rogueWaveIDenom`. -/
theorem rogueWaveIDenom_def (A B τ : ℝ) :
    rogueWaveIDenom A B τ =
      12 * A ^ 2 * B ^ 2 + 8 * A * B * Real.sqrt 3 + 144 * τ ^ 2 * A ^ 4 + 5 := by rfl
/-- Sum-of-squares decomposition
`rogueWaveIDenom A B τ = (2 * √3 * A * B + 2) ^ 2 + (12 * A ^ 2 * τ) ^ 2 + 1`. -/
theorem rogueWaveIDenom_eq_sos (A B τ : ℝ) :
    rogueWaveIDenom A B τ = (2 * Real.sqrt 3 * A * B + 2) ^ 2 + (12 * A ^ 2 * τ) ^ 2 + 1 := by
  rw [rogueWaveIDenom_def]
  linear_combination (-4 * A ^ 2 * B ^ 2) * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
/-- Uniform lower bound `1 ≤ rogueWaveIDenom A B τ` for all real `A, B, τ`. -/
theorem rogueWaveIDenom_ge_one (A B τ : ℝ) : 1 ≤ rogueWaveIDenom A B τ := by
  rw [rogueWaveIDenom_eq_sos]
  linarith [sq_nonneg (2 * Real.sqrt 3 * A * B + 2), sq_nonneg (12 * A ^ 2 * τ)]
/-- Strict positivity `0 < rogueWaveIDenom A B τ` for all real `A, B, τ`. -/
theorem rogueWaveIDenom_pos (A B τ : ℝ) : 0 < rogueWaveIDenom A B τ :=
  zero_lt_one.trans_le (rogueWaveIDenom_ge_one A B τ)
/-- Nonvanishing `rogueWaveIDenom A B τ ≠ 0` for all real `A, B, τ`. -/
theorem rogueWaveIDenom_ne_zero (A B τ : ℝ) : rogueWaveIDenom A B τ ≠ 0 :=
  (rogueWaveIDenom_pos A B τ).ne'

/-- First wavefunction component `χ(ξ, τ)` of the type I rogue wave solution. -/
noncomputable def rogueWaveIChi (d₂ q ξ τ : ℝ) : ℂ :=
  let A := d₂ + 3 * q; let d₁ := d₂ - 2 * A; let B := ξ + 6 * q * τ
  (A : ℂ) * Complex.exp (I * ((d₁ * ξ + (16 * A ^ 2 - d₁ ^ 2) * τ : ℝ) : ℂ)) *
    (-1 - I * (Real.sqrt 3 : ℂ) + (((-6 * A * B * Real.sqrt 3 - 36 * τ * A ^ 2 * Real.sqrt 3 -
      3 : ℝ) : ℂ) + I * ((36 * A ^ 2 * τ + 6 * A * B + 5 * Real.sqrt 3 : ℝ) : ℂ)) /
        (rogueWaveIDenom A B τ : ℂ))
/-- Unfolding equation for `rogueWaveIChi`. -/
theorem rogueWaveIChi_def (d₂ q ξ τ : ℝ) :
    rogueWaveIChi d₂ q ξ τ =
      let A := d₂ + 3 * q; let d₁ := d₂ - 2 * A; let B := ξ + 6 * q * τ
      (A : ℂ) * Complex.exp (I * ((d₁ * ξ + (16 * A ^ 2 - d₁ ^ 2) * τ : ℝ) : ℂ)) *
        (-1 - I * (Real.sqrt 3 : ℂ) + (((-6 * A * B * Real.sqrt 3 - 36 * τ * A ^ 2 * Real.sqrt 3 -
          3 : ℝ) : ℂ) + I * ((36 * A ^ 2 * τ + 6 * A * B + 5 * Real.sqrt 3 : ℝ) : ℂ)) /
            (rogueWaveIDenom A B τ : ℂ)) := by rfl

/-- Second wavefunction component `φ(ξ, τ)` of the type I rogue wave solution. -/
noncomputable def rogueWaveIPhi (d₂ q ξ τ : ℝ) : ℂ :=
  let A := d₂ + 3 * q; let B := ξ + 6 * q * τ
  (A : ℂ) * Complex.exp (I * ((d₂ * ξ + (16 * A ^ 2 - d₂ ^ 2) * τ : ℝ) : ℂ)) *
    (-1 + I * (Real.sqrt 3 : ℂ) + (((-6 * A * B * Real.sqrt 3 + 36 * τ * A ^ 2 * Real.sqrt 3 -
      3 : ℝ) : ℂ) + I * ((36 * A ^ 2 * τ - 6 * A * B - 5 * Real.sqrt 3 : ℝ) : ℂ)) /
        (rogueWaveIDenom A B τ : ℂ))
/-- Unfolding equation for `rogueWaveIPhi`. -/
theorem rogueWaveIPhi_def (d₂ q ξ τ : ℝ) :
    rogueWaveIPhi d₂ q ξ τ =
      let A := d₂ + 3 * q; let B := ξ + 6 * q * τ
      (A : ℂ) * Complex.exp (I * ((d₂ * ξ + (16 * A ^ 2 - d₂ ^ 2) * τ : ℝ) : ℂ)) *
        (-1 + I * (Real.sqrt 3 : ℂ) + (((-6 * A * B * Real.sqrt 3 + 36 * τ * A ^ 2 * Real.sqrt 3 -
          3 : ℝ) : ℂ) + I * ((36 * A ^ 2 * τ - 6 * A * B - 5 * Real.sqrt 3 : ℝ) : ℂ)) /
            (rogueWaveIDenom A B τ : ℂ)) := by rfl

private noncomputable def rwID : BivarPoly4 :=
  ⟨⟨5, 8 * Real.sqrt 3, 12, 0, 0⟩, z4, ⟨144, 0, 0, 0, 0⟩, z4, z4⟩
private noncomputable def rwIG1 : BivarPoly4 :=
  ⟨⟨-3, -6 * Real.sqrt 3, 0, 0, 0⟩, ⟨-36 * Real.sqrt 3, 0, 0, 0, 0⟩, z4, z4, z4⟩
private noncomputable def rwIH1 : BivarPoly4 :=
  ⟨⟨5 * Real.sqrt 3, 6, 0, 0, 0⟩, ⟨36, 0, 0, 0, 0⟩, z4, z4, z4⟩
private noncomputable def rwIG2 : BivarPoly4 :=
  ⟨⟨-3, -6 * Real.sqrt 3, 0, 0, 0⟩, ⟨36 * Real.sqrt 3, 0, 0, 0, 0⟩, z4, z4, z4⟩
private noncomputable def rwIH2 : BivarPoly4 :=
  ⟨⟨-5 * Real.sqrt 3, -6, 0, 0, 0⟩, ⟨36, 0, 0, 0, 0⟩, z4, z4, z4⟩
private lemma rwID_ne_zero (u v : ℝ) : rwID.eval u v ≠ 0 := by
  have heq : rwID.eval u v = rogueWaveIDenom 1 u v := by
    simp only [rwID, BivarPoly4.eval, Poly4.eval, z4, rogueWaveIDenom]; ring
  exact heq ▸ rogueWaveIDenom_ne_zero 1 u v
private lemma rogueWaveIChi_eq (d₂ q : ℝ) :
    rogueWaveIChi d₂ q =
      hirotaWave rwID rwIG1 rwIH1 (d₂ + 3 * q) q (d₂ - 2 * (d₂ + 3 * q)) (-1) := by
  ext ξ τ; rw [rogueWaveIChi_def, hirotaWave]
  simp only [rwID, rwIG1, rwIH1, BivarPoly4.eval, Poly4.eval, z4, rogueWaveIDenom,
    div_eq_mul_inv, ofReal_inv]; push_cast; ring
private lemma rogueWaveIPhi_eq (d₂ q : ℝ) :
    rogueWaveIPhi d₂ q = hirotaWave rwID rwIG2 rwIH2 (d₂ + 3 * q) q d₂ 1 := by
  ext ξ τ; rw [rogueWaveIPhi_def, hirotaWave]
  simp only [rwID, rwIG2, rwIH2, BivarPoly4.eval, Poly4.eval, z4, rogueWaveIDenom,
    div_eq_mul_inv, ofReal_inv]; push_cast; ring

/-- Joint `C^∞` smoothness of `rogueWaveIChi d₂ q` on `ℝ × ℝ`. -/
theorem contDiff_rogueWaveIChi (d₂ q : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (rogueWaveIChi d₂ q)) :=
  rogueWaveIChi_eq d₂ q ▸ contDiff_hirotaWave rwID rwIG1 rwIH1 rwID_ne_zero _ _ _ _
/-- Joint `C^∞` smoothness of `rogueWaveIPhi d₂ q` on `ℝ × ℝ`. -/
theorem contDiff_rogueWaveIPhi (d₂ q : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (rogueWaveIPhi d₂ q)) :=
  rogueWaveIPhi_eq d₂ q ▸ contDiff_hirotaWave rwID rwIG2 rwIH2 rwID_ne_zero _ _ _ _

/-- The type I rogue wave pair `(rogueWaveIChi d₂ q, rogueWaveIPhi d₂ q)` solves the focusing
Manakov system at every `(ξ, τ) ∈ ℝ × ℝ` for all real parameters `d₂, q`. -/
theorem solvesManakov1D_rogueWaveI (d₂ q ξ τ : ℝ) :
    SolvesManakov1D (rogueWaveIChi d₂ q) (rogueWaveIPhi d₂ q) ξ τ := by
  rw [rogueWaveIChi_eq, rogueWaveIPhi_eq]
  set s : ℝ := Real.sqrt 3; have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply solvesManakov1D_of_hirota rwID rwIG1 rwIH1 rwIG2 rwIH2 rwID_ne_zero d₂ q
  · intro u v
    simp only [rwID, rwIG1, rwIH1, rwIG2, rwIH2, BivarPoly4.eval, BivarPoly4.du,
      Poly4.eval, Poly4.du, z4, mul_zero, zero_mul, add_zero]
    linear_combination (64 + 2592 * v ^ 2 + 41472 * v ^ 4 + 4608 * u * v ^ 2 * s + 72 * u ^ 2 +
      128 * u ^ 2 * s ^ 2 + 6912 * u ^ 2 * v ^ 2 + 384 * u ^ 3 * s + 288 * u ^ 4) * hs2
  · intro u v
    simp only [hirotaRe, hirotaIm, rwID, rwIG1, rwIH1, BivarPoly4.eval, BivarPoly4.du,
      BivarPoly4.evalDv, Poly4.eval, Poly4.du, z4, mul_zero, zero_mul, add_zero, zero_add]
    exact ⟨by linear_combination 144 * hs2,
      by linear_combination (128 * s - 576 * v + 96 * u) * hs2⟩
  · intro u v
    simp only [hirotaRe, hirotaIm, rwID, rwIG2, rwIH2, BivarPoly4.eval, BivarPoly4.du,
      BivarPoly4.evalDv, Poly4.eval, Poly4.du, z4, mul_zero, zero_mul, add_zero, zero_add]
    exact ⟨by linear_combination 144 * hs2,
      by linear_combination (-128 * s - 576 * v - 96 * u) * hs2⟩

/-! ### Rogue Wave Solutions of Type II -/

/-- Real polynomial denominator `D` for the type II rogue wave of the focusing Manakov system. -/
noncomputable def rogueWaveIIDenom (A B τ : ℝ) : ℝ :=
  1 + 4 * Real.sqrt 3 * A * B + 24 * A ^ 2 * B ^ 2 + 16 * Real.sqrt 3 * A ^ 3 * B ^ 3 +
    12 * A ^ 4 * B ^ 4 + 48 * A ^ 4 * (9 + 8 * Real.sqrt 3 * A * B + 6 * A ^ 2 * B ^ 2) * τ ^ 2 +
    1728 * A ^ 8 * τ ^ 4
/-- Unfolding equation for `rogueWaveIIDenom`. -/
theorem rogueWaveIIDenom_def (A B τ : ℝ) :
    rogueWaveIIDenom A B τ = 1 + 4 * Real.sqrt 3 * A * B + 24 * A ^ 2 * B ^ 2 +
      16 * Real.sqrt 3 * A ^ 3 * B ^ 3 + 12 * A ^ 4 * B ^ 4 +
      48 * A ^ 4 * (9 + 8 * Real.sqrt 3 * A * B + 6 * A ^ 2 * B ^ 2) * τ ^ 2 +
      1728 * A ^ 8 * τ ^ 4 := by rfl
/-- Sum-of-squares identity for `3 * rogueWaveIIDenom A B τ` in terms of `w = √3 * A * B + 1`
and `v = A ^ 2 * τ`. -/
theorem three_mul_rogueWaveIIDenom_eq_sos (A B τ : ℝ) :
    let w : ℝ := Real.sqrt 3 * A * B + 1; let v : ℝ := A ^ 2 * τ
    3 * rogueWaveIIDenom A B τ = (2 * w ^ 2 - 1) ^ 2 + (2 * w - 1) ^ 2 + 1 +
      144 * (2 * (w + 1) ^ 2 + 1) * v ^ 2 + 5184 * v ^ 4 := by
  intro w v; rw [rogueWaveIIDenom_def]; dsimp only [w, v]
  set s : ℝ := Real.sqrt 3; have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (-4 * (s ^ 2 + 3) * (A * B) ^ 4 - 16 * s * (A * B) ^ 3 -
    24 * (A * B) ^ 2 - 288 * (A * B) ^ 2 * (A ^ 2 * τ) ^ 2) * hs2
/-- Uniform lower bound `1 / 3 ≤ rogueWaveIIDenom A B τ` for all real `A, B, τ`. -/
theorem one_third_le_rogueWaveIIDenom (A B τ : ℝ) : (1 / 3 : ℝ) ≤ rogueWaveIIDenom A B τ := by
  have hsos := three_mul_rogueWaveIIDenom_eq_sos A B τ; dsimp only at hsos
  set w : ℝ := Real.sqrt 3 * A * B + 1; set v : ℝ := A ^ 2 * τ
  have h3 : 0 ≤ 144 * (2 * (w + 1) ^ 2 + 1) * v ^ 2 := by positivity
  have h4 : 0 ≤ 5184 * v ^ 4 := by positivity
  linarith [sq_nonneg (2 * w ^ 2 - 1), sq_nonneg (2 * w - 1)]
/-- Strict positivity `0 < rogueWaveIIDenom A B τ` for all real `A, B, τ`. -/
theorem rogueWaveIIDenom_pos (A B τ : ℝ) : 0 < rogueWaveIIDenom A B τ :=
  lt_of_lt_of_le (by norm_num) (one_third_le_rogueWaveIIDenom A B τ)
/-- Nonvanishing `rogueWaveIIDenom A B τ ≠ 0` for all real `A, B, τ`. -/
theorem rogueWaveIIDenom_ne_zero (A B τ : ℝ) : rogueWaveIIDenom A B τ ≠ 0 :=
  (rogueWaveIIDenom_pos A B τ).ne'

/-- Real numerator polynomial `G₁` for the first component of the type II rogue wave. -/
noncomputable def rogueWaveIIG1 (A B τ : ℝ) : ℝ :=
  -3 * (-1 + 6 * A ^ 2 * B ^ 2 + 4 * Real.sqrt 3 * A ^ 3 * B ^ 3 +
    4 * A ^ 2 * (Real.sqrt 3 + 12 * A * B + 6 * Real.sqrt 3 * A ^ 2 * B ^ 2) * τ +
    24 * A ^ 4 * (3 + 2 * Real.sqrt 3 * A * B) * τ ^ 2 + 288 * Real.sqrt 3 * A ^ 6 * τ ^ 3)
/-- Unfolding equation for `rogueWaveIIG1`. -/
theorem rogueWaveIIG1_def (A B τ : ℝ) :
    rogueWaveIIG1 A B τ = -3 * (-1 + 6 * A ^ 2 * B ^ 2 + 4 * Real.sqrt 3 * A ^ 3 * B ^ 3 +
      4 * A ^ 2 * (Real.sqrt 3 + 12 * A * B + 6 * Real.sqrt 3 * A ^ 2 * B ^ 2) * τ +
      24 * A ^ 4 * (3 + 2 * Real.sqrt 3 * A * B) * τ ^ 2 +
      288 * Real.sqrt 3 * A ^ 6 * τ ^ 3) := by rfl

/-- Real numerator polynomial `G₂` for the second component of the type II rogue wave. -/
noncomputable def rogueWaveIIG2 (A B τ : ℝ) : ℝ :=
  3 * (1 - 6 * A ^ 2 * B ^ 2 - 4 * Real.sqrt 3 * A ^ 3 * B ^ 3 +
    4 * A ^ 2 * (Real.sqrt 3 + 12 * A * B + 6 * Real.sqrt 3 * A ^ 2 * B ^ 2) * τ -
    24 * A ^ 4 * (3 + 2 * Real.sqrt 3 * A * B) * τ ^ 2 + 288 * Real.sqrt 3 * A ^ 6 * τ ^ 3)
/-- Unfolding equation for `rogueWaveIIG2`. -/
theorem rogueWaveIIG2_def (A B τ : ℝ) :
    rogueWaveIIG2 A B τ = 3 * (1 - 6 * A ^ 2 * B ^ 2 - 4 * Real.sqrt 3 * A ^ 3 * B ^ 3 +
      4 * A ^ 2 * (Real.sqrt 3 + 12 * A * B + 6 * Real.sqrt 3 * A ^ 2 * B ^ 2) * τ -
      24 * A ^ 4 * (3 + 2 * Real.sqrt 3 * A * B) * τ ^ 2 +
      288 * Real.sqrt 3 * A ^ 6 * τ ^ 3) := by rfl

/-- Imaginary numerator polynomial `H₁` for the first component of the type II rogue wave. -/
noncomputable def rogueWaveIIH1 (A B τ : ℝ) : ℝ :=
  Real.sqrt 3 + 12 * A * B + 18 * Real.sqrt 3 * A ^ 2 * B ^ 2 + 12 * A ^ 3 * B ^ 3 +
    12 * A ^ 2 * (9 + 8 * Real.sqrt 3 * A * B + 6 * A ^ 2 * B ^ 2) * τ +
    24 * A ^ 4 * (13 * Real.sqrt 3 + 6 * A * B) * τ ^ 2 + 864 * A ^ 6 * τ ^ 3
/-- Unfolding equation for `rogueWaveIIH1`. -/
theorem rogueWaveIIH1_def (A B τ : ℝ) :
    rogueWaveIIH1 A B τ = Real.sqrt 3 + 12 * A * B + 18 * Real.sqrt 3 * A ^ 2 * B ^ 2 +
      12 * A ^ 3 * B ^ 3 + 12 * A ^ 2 * (9 + 8 * Real.sqrt 3 * A * B + 6 * A ^ 2 * B ^ 2) * τ +
      24 * A ^ 4 * (13 * Real.sqrt 3 + 6 * A * B) * τ ^ 2 + 864 * A ^ 6 * τ ^ 3 := by rfl

/-- Imaginary numerator polynomial `H₂` for the second component of the type II rogue wave. -/
noncomputable def rogueWaveIIH2 (A B τ : ℝ) : ℝ :=
  -Real.sqrt 3 - 12 * A * B - 18 * Real.sqrt 3 * A ^ 2 * B ^ 2 - 12 * A ^ 3 * B ^ 3 +
    12 * A ^ 2 * (9 + 8 * Real.sqrt 3 * A * B + 6 * A ^ 2 * B ^ 2) * τ -
    24 * A ^ 4 * (13 * Real.sqrt 3 + 6 * A * B) * τ ^ 2 + 864 * A ^ 6 * τ ^ 3
/-- Unfolding equation for `rogueWaveIIH2`. -/
theorem rogueWaveIIH2_def (A B τ : ℝ) :
    rogueWaveIIH2 A B τ = -Real.sqrt 3 - 12 * A * B - 18 * Real.sqrt 3 * A ^ 2 * B ^ 2 -
      12 * A ^ 3 * B ^ 3 + 12 * A ^ 2 * (9 + 8 * Real.sqrt 3 * A * B + 6 * A ^ 2 * B ^ 2) * τ -
      24 * A ^ 4 * (13 * Real.sqrt 3 + 6 * A * B) * τ ^ 2 + 864 * A ^ 6 * τ ^ 3 := by rfl

/-- First wavefunction component `χ(ξ, τ)` of the type II rogue wave solution. -/
noncomputable def rogueWaveIIChi (d₂ q ξ τ : ℝ) : ℂ :=
  let A := d₂ + 3 * q; let d₁ := d₂ - 2 * A; let B := ξ + 6 * q * τ
  (A : ℂ) * (-1 - I * (Real.sqrt 3 : ℂ) +
    ((rogueWaveIIG1 A B τ : ℂ) + I * (rogueWaveIIH1 A B τ : ℂ)) / (rogueWaveIIDenom A B τ : ℂ)) *
    Complex.exp (I * ((d₁ * ξ + (16 * A ^ 2 - d₁ ^ 2) * τ : ℝ) : ℂ))
/-- Unfolding equation for `rogueWaveIIChi`. -/
theorem rogueWaveIIChi_def (d₂ q ξ τ : ℝ) :
    rogueWaveIIChi d₂ q ξ τ =
      let A := d₂ + 3 * q; let d₁ := d₂ - 2 * A; let B := ξ + 6 * q * τ
      (A : ℂ) * (-1 - I * (Real.sqrt 3 : ℂ) +
        ((rogueWaveIIG1 A B τ : ℂ) + I * (rogueWaveIIH1 A B τ : ℂ)) /
          (rogueWaveIIDenom A B τ : ℂ)) *
        Complex.exp (I * ((d₁ * ξ + (16 * A ^ 2 - d₁ ^ 2) * τ : ℝ) : ℂ)) := by rfl

/-- Second wavefunction component `φ(ξ, τ)` of the type II rogue wave solution. -/
noncomputable def rogueWaveIIPhi (d₂ q ξ τ : ℝ) : ℂ :=
  let A := d₂ + 3 * q; let B := ξ + 6 * q * τ
  (A : ℂ) * (-1 + I * (Real.sqrt 3 : ℂ) +
    ((rogueWaveIIG2 A B τ : ℂ) + I * (rogueWaveIIH2 A B τ : ℂ)) / (rogueWaveIIDenom A B τ : ℂ)) *
    Complex.exp (I * ((d₂ * ξ + (16 * A ^ 2 - d₂ ^ 2) * τ : ℝ) : ℂ))
/-- Unfolding equation for `rogueWaveIIPhi`. -/
theorem rogueWaveIIPhi_def (d₂ q ξ τ : ℝ) :
    rogueWaveIIPhi d₂ q ξ τ =
      let A := d₂ + 3 * q; let B := ξ + 6 * q * τ
      (A : ℂ) * (-1 + I * (Real.sqrt 3 : ℂ) +
        ((rogueWaveIIG2 A B τ : ℂ) + I * (rogueWaveIIH2 A B τ : ℂ)) /
          (rogueWaveIIDenom A B τ : ℂ)) *
        Complex.exp (I * ((d₂ * ξ + (16 * A ^ 2 - d₂ ^ 2) * τ : ℝ) : ℂ)) := by rfl

private noncomputable def rwIID : BivarPoly4 :=
  ⟨⟨1, 4 * Real.sqrt 3, 24, 16 * Real.sqrt 3, 12⟩, z4,
    ⟨432, 384 * Real.sqrt 3, 288, 0, 0⟩, z4, ⟨1728, 0, 0, 0, 0⟩⟩
private noncomputable def rwIIG1 : BivarPoly4 :=
  ⟨⟨3, 0, -18, -12 * Real.sqrt 3, 0⟩, ⟨-12 * Real.sqrt 3, -144, -72 * Real.sqrt 3, 0, 0⟩,
    ⟨-216, -144 * Real.sqrt 3, 0, 0, 0⟩, ⟨-864 * Real.sqrt 3, 0, 0, 0, 0⟩, z4⟩
private noncomputable def rwIIG2 : BivarPoly4 :=
  ⟨⟨3, 0, -18, -12 * Real.sqrt 3, 0⟩, ⟨12 * Real.sqrt 3, 144, 72 * Real.sqrt 3, 0, 0⟩,
    ⟨-216, -144 * Real.sqrt 3, 0, 0, 0⟩, ⟨864 * Real.sqrt 3, 0, 0, 0, 0⟩, z4⟩
private noncomputable def rwIIH1 : BivarPoly4 :=
  ⟨⟨Real.sqrt 3, 12, 18 * Real.sqrt 3, 12, 0⟩, ⟨108, 96 * Real.sqrt 3, 72, 0, 0⟩,
    ⟨312 * Real.sqrt 3, 144, 0, 0, 0⟩, ⟨864, 0, 0, 0, 0⟩, z4⟩
private noncomputable def rwIIH2 : BivarPoly4 :=
  ⟨⟨-Real.sqrt 3, -12, -18 * Real.sqrt 3, -12, 0⟩, ⟨108, 96 * Real.sqrt 3, 72, 0, 0⟩,
    ⟨-312 * Real.sqrt 3, -144, 0, 0, 0⟩, ⟨864, 0, 0, 0, 0⟩, z4⟩
private lemma rwIID_ne_zero (u v : ℝ) : rwIID.eval u v ≠ 0 := by
  have heq : rwIID.eval u v = rogueWaveIIDenom 1 u v := by
    simp only [rwIID, BivarPoly4.eval, Poly4.eval, z4, rogueWaveIIDenom]; ring
  exact heq ▸ rogueWaveIIDenom_ne_zero 1 u v
private lemma rogueWaveIIChi_eq (d₂ q : ℝ) :
    rogueWaveIIChi d₂ q =
      hirotaWave rwIID rwIIG1 rwIIH1 (d₂ + 3 * q) q (d₂ - 2 * (d₂ + 3 * q)) (-1) := by
  ext ξ τ; rw [rogueWaveIIChi_def, hirotaWave]
  simp only [rwIID, rwIIG1, rwIIH1, BivarPoly4.eval, Poly4.eval, z4, rogueWaveIIDenom,
    rogueWaveIIG1, rogueWaveIIH1, div_eq_mul_inv, ofReal_inv]; push_cast; ring
private lemma rogueWaveIIPhi_eq (d₂ q : ℝ) :
    rogueWaveIIPhi d₂ q = hirotaWave rwIID rwIIG2 rwIIH2 (d₂ + 3 * q) q d₂ 1 := by
  ext ξ τ; rw [rogueWaveIIPhi_def, hirotaWave]
  simp only [rwIID, rwIIG2, rwIIH2, BivarPoly4.eval, Poly4.eval, z4, rogueWaveIIDenom,
    rogueWaveIIG2, rogueWaveIIH2, div_eq_mul_inv, ofReal_inv]; push_cast; ring

/-- Joint `C^∞` smoothness of `rogueWaveIIChi d₂ q` on `ℝ × ℝ`. -/
theorem contDiff_rogueWaveIIChi (d₂ q : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (rogueWaveIIChi d₂ q)) :=
  rogueWaveIIChi_eq d₂ q ▸ contDiff_hirotaWave rwIID rwIIG1 rwIIH1 rwIID_ne_zero _ _ _ _
/-- Joint `C^∞` smoothness of `rogueWaveIIPhi d₂ q` on `ℝ × ℝ`. -/
theorem contDiff_rogueWaveIIPhi (d₂ q : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (rogueWaveIIPhi d₂ q)) :=
  rogueWaveIIPhi_eq d₂ q ▸ contDiff_hirotaWave rwIID rwIIG2 rwIIH2 rwIID_ne_zero _ _ _ _

/-- The type II rogue wave pair `(rogueWaveIIChi d₂ q, rogueWaveIIPhi d₂ q)` solves the focusing
Manakov system at every `(ξ, τ) ∈ ℝ × ℝ` for all real parameters `d₂, q`. -/
theorem solvesManakov1D_rogueWaveII (d₂ q ξ τ : ℝ) :
    SolvesManakov1D (rogueWaveIIChi d₂ q) (rogueWaveIIPhi d₂ q) ξ τ := by
  rw [rogueWaveIIChi_eq, rogueWaveIIPhi_eq]
  set s : ℝ := Real.sqrt 3; have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply solvesManakov1D_of_hirota rwIID rwIIG1 rwIIH1 rwIIG2 rwIIH2 rwIID_ne_zero d₂ q
  · intro u v
    simp only [rwIID, rwIIG1, rwIIH1, rwIIG2, rwIIH2, BivarPoly4.eval, BivarPoly4.du,
      Poly4.eval, Poly4.du, z4, mul_zero, zero_mul, add_zero]
    linear_combination (16 + 3360 * v ^ 2 + 217728 * v ^ 4 + 2322432 * v ^ 6 + 5971968 * v ^ 8 +
      1920 * u * v ^ 2 * s + 211968 * u * v ^ 4 * s + 2654208 * u * v ^ 6 * s - 192 * u ^ 2 +
      32 * u ^ 2 * s ^ 2 + 6336 * u ^ 2 * v ^ 2 + 6144 * u ^ 2 * v ^ 2 * s ^ 2 +
      470016 * u ^ 2 * v ^ 4 + 294912 * u ^ 2 * v ^ 4 * s ^ 2 + 1990656 * u ^ 2 * v ^ 6 +
      96 * u ^ 3 * s + 21504 * u ^ 3 * v ^ 2 * s + 552960 * u ^ 3 * v ^ 4 * s + 72 * u ^ 4 +
      256 * u ^ 4 * s ^ 2 + 29952 * u ^ 4 * v ^ 2 + 24576 * u ^ 4 * v ^ 2 * s ^ 2 +
      248832 * u ^ 4 * v ^ 4 + 576 * u ^ 5 * s + 36864 * u ^ 5 * v ^ 2 * s + 576 * u ^ 6 +
      512 * u ^ 6 * s ^ 2 + 13824 * u ^ 6 * v ^ 2 + 768 * u ^ 7 * s + 288 * u ^ 8) * hs2
  · intro u v
    simp only [hirotaRe, hirotaIm, rwIID, rwIIG1, rwIIH1, BivarPoly4.eval, BivarPoly4.du,
      BivarPoly4.evalDv, Poly4.eval, Poly4.du, z4, mul_zero, zero_mul, add_zero, zero_add]
    exact ⟨by linear_combination (24 + 4032 * v ^ 2 + 165888 * v ^ 4 - 2304 * u * v -
        27648 * u * v ^ 3 - 336 * u ^ 2 + 20736 * u ^ 2 * v ^ 2 + 2304 * u ^ 3 * v +
        576 * u ^ 4) * hs2,
      by linear_combination (32 * s - 864 * v + 6144 * v ^ 2 * s - 89856 * v ^ 3 +
        294912 * v ^ 4 * s - 663552 * v ^ 5 + 96 * u - 31104 * u * v ^ 2 - 221184 * u * v ^ 4 -
        1728 * u ^ 2 * v - 27648 * u ^ 2 * v ^ 3 + 1248 * u ^ 3 - 4608 * u ^ 3 * v ^ 2 +
        1536 * u ^ 4 * s + 2304 * u ^ 4 * v + 1152 * u ^ 5) * hs2⟩
  · intro u v
    simp only [hirotaRe, hirotaIm, rwIID, rwIIG2, rwIIH2, BivarPoly4.eval, BivarPoly4.du,
      BivarPoly4.evalDv, Poly4.eval, Poly4.du, z4, mul_zero, zero_mul, add_zero, zero_add]
    exact ⟨by linear_combination (24 + 4032 * v ^ 2 + 165888 * v ^ 4 + 2304 * u * v +
        27648 * u * v ^ 3 - 336 * u ^ 2 + 20736 * u ^ 2 * v ^ 2 - 2304 * u ^ 3 * v +
        576 * u ^ 4) * hs2,
      by linear_combination (-32 * s - 864 * v - 6144 * v ^ 2 * s - 89856 * v ^ 3 -
        294912 * v ^ 4 * s - 663552 * v ^ 5 - 96 * u + 31104 * u * v ^ 2 + 221184 * u * v ^ 4 -
        1728 * u ^ 2 * v - 27648 * u ^ 2 * v ^ 3 - 1248 * u ^ 3 + 4608 * u ^ 3 * v ^ 2 -
        1536 * u ^ 4 * s + 2304 * u ^ 4 * v - 1152 * u ^ 5) * hs2⟩

end Papers.arxiv_2310_14440
