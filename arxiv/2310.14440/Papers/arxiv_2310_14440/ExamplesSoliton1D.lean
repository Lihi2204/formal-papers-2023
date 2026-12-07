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

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentLimit
public import Papers.arxiv_2310_14440.Defs
public import Papers.arxiv_2310_14440.ManakovSolutions
public import Papers.arxiv_2310_14440.Similarity1D
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # 1D Soliton Examples, Bending Dynamics, and Combined Existence Theorems

Formalizes the combined dark-bright soliton and rogue wave existence statements for the cubic
one-dimensional coupled variable-coefficient nonlinear Schrödinger (VCNLS) system across both sign
choices `l₀ = ±1`, together with the explicit confluent hypergeometric and periodic trigonometric
dark-bright soliton examples and their bending dynamics, under standard Lean axioms.

## Main declarations

- `solvesConstNLS1D_one_neg_two_star_of_solvesManakov1D`, `solvesVCNLS1D_of_solvesManakov1D_star`,
  `solvesVCNLS1D_darkBright`, `solvesVCNLS1D_darkBright_star`, `theorem1_darkBright`,
  `solvesVCNLS1D_rogueWaveI`, `solvesVCNLS1D_rogueWaveI_star`, `theorem1_rogueWaveI`,
  `solvesVCNLS1D_rogueWaveII`, `solvesVCNLS1D_rogueWaveII_star`, `theorem1_rogueWaveII`.
- `ex5Coeffs`, `ex5Transform`, `ex5Transform_alpha_eq_logDeriv`, `isRiccatiSolution1D_ex5`,
  `solvesVCNLS1D_ex5`, `exists_nhds_zero_ex5_domain`, `exists_nhds_zero_solvesVCNLS1D_ex5`,
  `ex5Transform_initial_values`, `tendsto_ex5Transform_alpha_zero`.
- `ex6Coeffs`, `ex6BendingTransform`, `ex6Transform`, `ex6BendLeft`, `ex6BendRight`,
  `isRiccatiSolution1D_ex6Bending`, `solvesVCNLS1D_ex6Bending`, `solvesVCNLS1D_ex6`,
  `solvesVCNLS1D_ex6BendLeft`, `solvesVCNLS1D_ex6BendRight`, `solvesVCNLS1D_ex6_fig6`.

## Source correspondence

- `main2.tex` (`arXiv:2310.14440v2`):
  - Section 3, Theorem 1 (`\ref{Th1}`, lines 224–307): `theorem1_darkBright`,
    `theorem1_rogueWaveI`, `theorem1_rogueWaveII`.
  - Subsection 3.2.1 (`\ref{Ex5a}`–`\ref{Ex5b}`, lines 541–579, Figure `\ref{Fig5}`):
    `ex5Coeffs`, `ex5Transform`, `isRiccatiSolution1D_ex5`, `solvesVCNLS1D_ex5`,
    `exists_nhds_zero_ex5_domain`.
  - Subsection 3.2.2 (`\ref{Ex6a}`–`\ref{Ex6b}`, lines 582–614, Figure `\ref{Fig6}`):
    `ex6Coeffs`, `ex6Transform`, `isRiccatiSolution1D_ex6`, `solvesVCNLS1D_ex6`,
    `solvesVCNLS1D_ex6_fig6`.
  - Subsection 3.3 (`main2.tex`, lines 617–636, Figure `\ref{Fig7}`):
    `ex6BendingTransform`, `ex6BendLeft`, `ex6BendRight`, `isRiccatiSolution1D_ex6Bending`,
    `solvesVCNLS1D_ex6Bending`, `solvesVCNLS1D_ex6BendLeft`, `solvesVCNLS1D_ex6BendRight`.

## Formalization Notes

Subsections 3.2.1–3.3 inherit the bright-soliton prefactor normalization from `\ref{Dark_Brightb}`
(`manakovBright` in `Papers/arxiv_2310_14440/ManakovSolutions.lean`); see
`README.md#formalization-notes`. All Riccati modulation functions and VCNLS coefficients in
`\ref{Ex5a}`–`\ref{Ex6b}` and Subsection 3.3 hold verbatim.
-/

public section

namespace Papers.arxiv_2310_14440

open Complex Filter Real Set Topology

/-! ### 1. Combined Soliton and Rogue Wave Existence (`\ref{Th1}`) -/

private lemma star_manakov_pde_eq {χ : ℝ → ℝ → ℂ} {N ξ τ : ℝ}
    (hpde : I * deriv (fun σ ↦ χ ξ σ) τ + deriv (fun y ↦ deriv (fun z ↦ χ z τ) y) ξ +
      ((2 * N : ℝ) : ℂ) * χ ξ τ = 0) :
    I * deriv (fun σ ↦ star (χ ξ σ)) τ -
      (1 : ℂ) * deriv (fun y ↦ deriv (fun z ↦ star (χ z τ)) y) ξ +
      ((1 * (-2) * N : ℝ) : ℂ) * star (χ ξ τ) = 0 := by
  have hconj := congrArg star hpde
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
    star_zero] at hconj
  rw [deriv.star, deriv.star', deriv.star, Complex.star_def]
  push_cast at hconj ⊢; linear_combination -hconj

/-- Complex conjugation transforms any focusing Manakov solution at `(ξ, τ)` into a solution of
the constant-coefficient coupled NLS system with `l₀ = 1`, `lam = -2`, and `s = 1`. -/
theorem solvesConstNLS1D_one_neg_two_star_of_solvesManakov1D {χ φ : ℝ → ℝ → ℂ} {ξ τ : ℝ}
    (hMan : SolvesManakov1D χ φ ξ τ) :
    SolvesConstNLS1D 1 (-2) 1 (fun y σ ↦ star (χ y σ)) (fun y σ ↦ star (φ y σ)) ξ τ := by
  rcases (solvesManakov1D_iff ..).mp hMan with ⟨hχu, hχx, hφu, hφx, hp1, hp2⟩
  rw [solvesConstNLS1D_iff]; simp only [norm_star, mul_one, Real.rpow_two]
  have hxx {ψ : ℝ → ℝ → ℂ} (h : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ψ z τ) y) ξ) :
      DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ star (ψ z τ)) y) ξ := by
    rw [show (fun y ↦ deriv (fun z ↦ star (ψ z τ)) y) =
      fun y ↦ star (deriv (fun z ↦ ψ z τ) y) from funext fun _ ↦ deriv.star]
    exact h.star
  exact ⟨hχu.star, hxx hχx, hφu.star, hxx hφx, star_manakov_pde_eq hp1, star_manakov_pde_eq hp2⟩

/-- Similarity reduction from focusing Manakov via complex conjugation to the cubic 1D VCNLS
system when the Riccati sign parameter is `l₀ = 1` and `h = -2 a β² μ`. -/
theorem solvesVCNLS1D_of_solvesManakov1D_star {C : VCNLSCoefficients1D}
    {P : SimilarityTransform1D} {χ φ : ℝ → ℝ → ℂ} {x t : ℝ} (hs : C.s = 1)
    (hRic : IsRiccatiSolution1D C P 1 t) (hμ : 0 < P.μ t)
    (hh : C.h t = -2 * C.a t * (P.β t) ^ 2 * P.μ t)
    (hMan : ∀ ξ, SolvesManakov1D χ φ ξ (P.γ t)) :
    SolvesVCNLS1D C (P.apply fun ξ τ ↦ star (χ ξ τ)) (P.apply fun ξ τ ↦ star (φ ξ τ)) x t :=
  solvesVCNLS1D_cubic_of_solvesConstNLS1D hs (Or.inl rfl) hRic hμ hh fun ξ ↦
    solvesConstNLS1D_one_neg_two_star_of_solvesManakov1D (hMan ξ)

private lemma theorem1_of_manakov {C : VCNLSCoefficients1D} {l₀ : ℝ} {χ₀ φ₀ : ℝ → ℝ → ℂ}
    (hs : C.s = 1) (hl₀ : l₀ = 1 ∨ l₀ = -1) (hMan : ∀ ξ τ, SolvesManakov1D χ₀ φ₀ ξ τ) :
    ∃ χ φ : ℝ → ℝ → ℂ,
      ((l₀ = -1 ∧ χ = χ₀ ∧ φ = φ₀) ∨
        (l₀ = 1 ∧ χ = (fun ξ τ ↦ star (χ₀ ξ τ)) ∧ φ = (fun ξ τ ↦ star (φ₀ ξ τ)))) ∧
      (∀ ξ τ, SolvesConstNLS1D l₀ (-2) 1 χ φ ξ τ) ∧
      (∀ (P : SimilarityTransform1D) (x t : ℝ),
        IsRiccatiSolution1D C P l₀ t → 0 < P.μ t →
          C.h t = -2 * C.a t * (P.β t) ^ 2 * P.μ t →
          SolvesVCNLS1D C (P.apply χ) (P.apply φ) x t) := by
  rcases hl₀ with rfl | rfl
  · exact ⟨fun ξ τ ↦ star (χ₀ ξ τ), fun ξ τ ↦ star (φ₀ ξ τ), Or.inr ⟨rfl, rfl, rfl⟩,
      fun ξ τ ↦ solvesConstNLS1D_one_neg_two_star_of_solvesManakov1D (hMan ξ τ),
      fun P x t hRic hμ hh ↦ solvesVCNLS1D_of_solvesManakov1D_star hs hRic hμ hh (hMan · _)⟩
  · exact ⟨χ₀, φ₀, Or.inl ⟨rfl, rfl, rfl⟩, hMan,
      fun P x t hRic hμ hh ↦ solvesVCNLS1D_of_solvesManakov1D hs hRic hμ hh (hMan · _)⟩

/-- Explicit similarity-transformed dark-bright soliton solution of the cubic 1D VCNLS system for
Riccati sign parameter `l₀ = -1` and nondegenerate bright amplitude `(a₃, b₃) ≠ (0, 0)`. -/
theorem solvesVCNLS1D_darkBright {C : VCNLSCoefficients1D} {P : SimilarityTransform1D}
    {C₀ e E a₃ b₃ x t : ℝ} (hs : C.s = 1) (hRic : IsRiccatiSolution1D C P (-1) t)
    (hμ : 0 < P.μ t) (hh : C.h t = -2 * C.a t * (P.β t) ^ 2 * P.μ t)
    (hab : a₃ ^ 2 + b₃ ^ 2 ≠ 0) :
    SolvesVCNLS1D C (P.apply (manakovDark C₀ e E))
      (P.apply (manakovBright C₀ e E a₃ b₃)) x t :=
  solvesVCNLS1D_of_solvesManakov1D hs hRic hμ hh fun ξ ↦
    solvesManakov1D_darkBright hab ξ (P.γ t)

/-- Explicit conjugated dark-bright soliton solution of the cubic 1D VCNLS system for Riccati
sign parameter `l₀ = 1` and nondegenerate bright amplitude `(a₃, b₃) ≠ (0, 0)`. -/
theorem solvesVCNLS1D_darkBright_star {C : VCNLSCoefficients1D} {P : SimilarityTransform1D}
    {C₀ e E a₃ b₃ x t : ℝ} (hs : C.s = 1) (hRic : IsRiccatiSolution1D C P 1 t)
    (hμ : 0 < P.μ t) (hh : C.h t = -2 * C.a t * (P.β t) ^ 2 * P.μ t)
    (hab : a₃ ^ 2 + b₃ ^ 2 ≠ 0) :
    SolvesVCNLS1D C (P.apply fun ξ τ ↦ star (manakovDark C₀ e E ξ τ))
      (P.apply fun ξ τ ↦ star (manakovBright C₀ e E a₃ b₃ ξ τ)) x t :=
  solvesVCNLS1D_of_solvesManakov1D_star hs hRic hμ hh fun ξ ↦
    solvesManakov1D_darkBright hab ξ (P.γ t)

/-- Combined dark-bright soliton existence for the cubic 1D VCNLS system under either sign choice
`l₀ = 1 ∨ l₀ = -1`: there exist explicit profile functions `(χ, φ)` (given directly by
`(manakovDark, manakovBright)` when `l₀ = -1` and by their complex conjugates when `l₀ = 1`)
solving the reduced constant-coefficient system and lifting via `P.apply` whenever `P` solves the
Riccati system with `0 < P.μ t` and `C.h t = -2 * C.a t * (P.β t) ^ 2 * P.μ t`. -/
theorem theorem1_darkBright {C : VCNLSCoefficients1D} {l₀ C₀ e E a₃ b₃ : ℝ}
    (hs : C.s = 1) (hl₀ : l₀ = 1 ∨ l₀ = -1) (hab : a₃ ^ 2 + b₃ ^ 2 ≠ 0) :
    ∃ χ φ : ℝ → ℝ → ℂ,
      ((l₀ = -1 ∧ χ = manakovDark C₀ e E ∧ φ = manakovBright C₀ e E a₃ b₃) ∨
        (l₀ = 1 ∧ χ = (fun ξ τ ↦ star (manakovDark C₀ e E ξ τ)) ∧
          φ = (fun ξ τ ↦ star (manakovBright C₀ e E a₃ b₃ ξ τ)))) ∧
      (∀ ξ τ, SolvesConstNLS1D l₀ (-2) 1 χ φ ξ τ) ∧
      (∀ (P : SimilarityTransform1D) (x t : ℝ),
        IsRiccatiSolution1D C P l₀ t → 0 < P.μ t →
          C.h t = -2 * C.a t * (P.β t) ^ 2 * P.μ t →
          SolvesVCNLS1D C (P.apply χ) (P.apply φ) x t) :=
  theorem1_of_manakov hs hl₀ (solvesManakov1D_darkBright hab)

/-- Explicit similarity-transformed type I rogue wave solution of the cubic 1D VCNLS system for
Riccati sign parameter `l₀ = -1`. -/
theorem solvesVCNLS1D_rogueWaveI {C : VCNLSCoefficients1D} {P : SimilarityTransform1D}
    (hs : C.s = 1) {t : ℝ} (hRic : IsRiccatiSolution1D C P (-1) t) (hμ : 0 < P.μ t)
    (hh : C.h t = -2 * C.a t * (P.β t) ^ 2 * P.μ t) (d₂ q x : ℝ) :
    SolvesVCNLS1D C (P.apply (rogueWaveIChi d₂ q)) (P.apply (rogueWaveIPhi d₂ q)) x t :=
  solvesVCNLS1D_of_solvesManakov1D hs hRic hμ hh fun ξ ↦
    solvesManakov1D_rogueWaveI d₂ q ξ (P.γ t)

/-- Explicit conjugated type I rogue wave solution of the cubic 1D VCNLS system for Riccati sign
parameter `l₀ = 1`. -/
theorem solvesVCNLS1D_rogueWaveI_star {C : VCNLSCoefficients1D} {P : SimilarityTransform1D}
    (hs : C.s = 1) {t : ℝ} (hRic : IsRiccatiSolution1D C P 1 t) (hμ : 0 < P.μ t)
    (hh : C.h t = -2 * C.a t * (P.β t) ^ 2 * P.μ t) (d₂ q x : ℝ) :
    SolvesVCNLS1D C (P.apply fun ξ τ ↦ star (rogueWaveIChi d₂ q ξ τ))
      (P.apply fun ξ τ ↦ star (rogueWaveIPhi d₂ q ξ τ)) x t :=
  solvesVCNLS1D_of_solvesManakov1D_star hs hRic hμ hh fun ξ ↦
    solvesManakov1D_rogueWaveI d₂ q ξ (P.γ t)

/-- Combined type I rogue wave existence for the cubic 1D VCNLS system across both sign choices
`l₀ = 1 ∨ l₀ = -1`. -/
theorem theorem1_rogueWaveI {C : VCNLSCoefficients1D} {l₀ : ℝ} (hs : C.s = 1)
    (hl₀ : l₀ = 1 ∨ l₀ = -1) (d₂ q : ℝ) :
    ∃ χ φ : ℝ → ℝ → ℂ,
      ((l₀ = -1 ∧ χ = rogueWaveIChi d₂ q ∧ φ = rogueWaveIPhi d₂ q) ∨
        (l₀ = 1 ∧ χ = (fun ξ τ ↦ star (rogueWaveIChi d₂ q ξ τ)) ∧
          φ = (fun ξ τ ↦ star (rogueWaveIPhi d₂ q ξ τ)))) ∧
      (∀ ξ τ, SolvesConstNLS1D l₀ (-2) 1 χ φ ξ τ) ∧
      (∀ (P : SimilarityTransform1D) (x t : ℝ),
        IsRiccatiSolution1D C P l₀ t → 0 < P.μ t →
          C.h t = -2 * C.a t * (P.β t) ^ 2 * P.μ t →
          SolvesVCNLS1D C (P.apply χ) (P.apply φ) x t) :=
  theorem1_of_manakov hs hl₀ (solvesManakov1D_rogueWaveI d₂ q)

/-- Explicit similarity-transformed type II rogue wave solution of the cubic 1D VCNLS system for
Riccati sign parameter `l₀ = -1`. -/
theorem solvesVCNLS1D_rogueWaveII {C : VCNLSCoefficients1D} {P : SimilarityTransform1D}
    (hs : C.s = 1) {t : ℝ} (hRic : IsRiccatiSolution1D C P (-1) t) (hμ : 0 < P.μ t)
    (hh : C.h t = -2 * C.a t * (P.β t) ^ 2 * P.μ t) (d₂ q x : ℝ) :
    SolvesVCNLS1D C (P.apply (rogueWaveIIChi d₂ q)) (P.apply (rogueWaveIIPhi d₂ q)) x t :=
  solvesVCNLS1D_of_solvesManakov1D hs hRic hμ hh fun ξ ↦
    solvesManakov1D_rogueWaveII d₂ q ξ (P.γ t)

/-- Explicit conjugated type II rogue wave solution of the cubic 1D VCNLS system for Riccati sign
parameter `l₀ = 1`. -/
theorem solvesVCNLS1D_rogueWaveII_star {C : VCNLSCoefficients1D} {P : SimilarityTransform1D}
    (hs : C.s = 1) {t : ℝ} (hRic : IsRiccatiSolution1D C P 1 t) (hμ : 0 < P.μ t)
    (hh : C.h t = -2 * C.a t * (P.β t) ^ 2 * P.μ t) (d₂ q x : ℝ) :
    SolvesVCNLS1D C (P.apply fun ξ τ ↦ star (rogueWaveIIChi d₂ q ξ τ))
      (P.apply fun ξ τ ↦ star (rogueWaveIIPhi d₂ q ξ τ)) x t :=
  solvesVCNLS1D_of_solvesManakov1D_star hs hRic hμ hh fun ξ ↦
    solvesManakov1D_rogueWaveII d₂ q ξ (P.γ t)

/-- Combined type II rogue wave existence for the cubic 1D VCNLS system across both sign choices
`l₀ = 1 ∨ l₀ = -1`. -/
theorem theorem1_rogueWaveII {C : VCNLSCoefficients1D} {l₀ : ℝ} (hs : C.s = 1)
    (hl₀ : l₀ = 1 ∨ l₀ = -1) (d₂ q : ℝ) :
    ∃ χ φ : ℝ → ℝ → ℂ,
      ((l₀ = -1 ∧ χ = rogueWaveIIChi d₂ q ∧ φ = rogueWaveIIPhi d₂ q) ∨
        (l₀ = 1 ∧ χ = (fun ξ τ ↦ star (rogueWaveIIChi d₂ q ξ τ)) ∧
          φ = (fun ξ τ ↦ star (rogueWaveIIPhi d₂ q ξ τ)))) ∧
      (∀ ξ τ, SolvesConstNLS1D l₀ (-2) 1 χ φ ξ τ) ∧
      (∀ (P : SimilarityTransform1D) (x t : ℝ),
        IsRiccatiSolution1D C P l₀ t → 0 < P.μ t →
          C.h t = -2 * C.a t * (P.β t) ^ 2 * P.μ t →
          SolvesVCNLS1D C (P.apply χ) (P.apply φ) x t) :=
  theorem1_of_manakov hs hl₀ (solvesManakov1D_rogueWaveII d₂ q)

/-! ### 2. Confluent Hypergeometric Dark-Bright Soliton (`\ref{Ex5a}`–`\ref{Ex5b}`) -/

/-- Cubic VCNLS coefficient tuple with `a(t) = 2`, `b(t) = (t + 1) / 2`, `c(t) = -2`,
`d(t) = -1`, `f(t) = 0`, `g(t) = 0`, and confluent hypergeometric nonlinearity management
`h(t) = -4 / (₀F₁(2/3, -4 t³ / 9) - 2 t ₀F₁(4/3, -4 t³ / 9))`. -/
noncomputable def ex5Coeffs : VCNLSCoefficients1D where
  a _ := 2; b t := (t + 1) / 2; c _ := -2; d _ := -1; f _ := 0; g _ := 0
  h t := -4 / ((Complex.hypergeometric0F1 (2 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re -
    2 * t * (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re)
  s := 1

@[simp] theorem ex5Coeffs_a (t : ℝ) : ex5Coeffs.a t = 2 := (rfl)
@[simp] theorem ex5Coeffs_b (t : ℝ) : ex5Coeffs.b t = (t + 1) / 2 := (rfl)
@[simp] theorem ex5Coeffs_c (t : ℝ) : ex5Coeffs.c t = -2 := (rfl)
@[simp] theorem ex5Coeffs_d (t : ℝ) : ex5Coeffs.d t = -1 := (rfl)
@[simp] theorem ex5Coeffs_f (t : ℝ) : ex5Coeffs.f t = 0 := (rfl)
@[simp] theorem ex5Coeffs_g (t : ℝ) : ex5Coeffs.g t = 0 := (rfl)
@[simp] theorem ex5Coeffs_h (t : ℝ) :
    ex5Coeffs.h t = -4 / ((Complex.hypergeometric0F1 (2 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re -
      2 * t * (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re) := (rfl)
@[simp] theorem ex5Coeffs_s : ex5Coeffs.s = 1 := (rfl)

/-- Confluent hypergeometric similarity transformation `(α, β, γ, δ, ε, κ, μ)` associated with
`ex5Coeffs`. -/
noncomputable def ex5Transform : SimilarityTransform1D where
  α t := 1 / 4 + 1 / (8 * t) +
    1 / (-8 * t * (Complex.hypergeometric0F1 (2 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re *
        (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re +
      16 * t ^ 2 * ((Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re) ^ 2) -
    t ^ 2 * (Complex.hypergeometric0F1 (7 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re /
      (8 * (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re)
  β t := 1 / ((Complex.hypergeometric0F1 (2 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re -
    2 * t * (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re)
  γ t := 2 * t * (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re /
    ((Complex.hypergeometric0F1 (2 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re -
      2 * t * (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re)
  δ t := 1 / ((Complex.hypergeometric0F1 (2 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re -
    2 * t * (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re)
  ε t := -4 * t * (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re /
    ((Complex.hypergeometric0F1 (2 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re -
      2 * t * (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re)
  κ t := -2 * t * (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re /
    ((Complex.hypergeometric0F1 (2 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re -
      2 * t * (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re)
  μ t := (Complex.hypergeometric0F1 (2 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re -
    2 * t * (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re

@[simp] theorem ex5Transform_alpha (t : ℝ) :
    ex5Transform.α t = 1 / 4 + 1 / (8 * t) +
      1 / (-8 * t * (Complex.hypergeometric0F1 (2 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re *
          (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re +
        16 * t ^ 2 * ((Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re) ^ 2) -
      t ^ 2 * (Complex.hypergeometric0F1 (7 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re /
        (8 * (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re) := (rfl)
@[simp] theorem ex5Transform_beta (t : ℝ) :
    ex5Transform.β t = 1 / ((Complex.hypergeometric0F1 (2 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re -
      2 * t * (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re) := (rfl)
@[simp] theorem ex5Transform_gamma (t : ℝ) :
    ex5Transform.γ t = 2 * t * (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re /
      ((Complex.hypergeometric0F1 (2 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re -
        2 * t * (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re) := (rfl)
@[simp] theorem ex5Transform_delta (t : ℝ) :
    ex5Transform.δ t = 1 / ((Complex.hypergeometric0F1 (2 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re -
      2 * t * (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re) := (rfl)
@[simp] theorem ex5Transform_epsilon (t : ℝ) :
    ex5Transform.ε t = -4 * t * (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re /
      ((Complex.hypergeometric0F1 (2 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re -
        2 * t * (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re) := (rfl)
@[simp] theorem ex5Transform_kappa (t : ℝ) :
    ex5Transform.κ t = -2 * t * (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re /
      ((Complex.hypergeometric0F1 (2 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re -
        2 * t * (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re) := (rfl)
@[simp] theorem ex5Transform_mu (t : ℝ) :
    ex5Transform.μ t = (Complex.hypergeometric0F1 (2 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re -
      2 * t * (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re := (rfl)

private lemma pos_ofReal_add_nat_ne_zero {b : ℝ} (hb : 0 < b) (n : ℕ) : (b : ℂ) + n ≠ 0 := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (by positivity)
private lemma hypergeometric0F1_contiguous {b : ℂ} (hb0 : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    Complex.hypergeometric0F1 b z = Complex.hypergeometric0F1 (b + 1) z +
      z / (b * (b + 1)) * Complex.hypergeometric0F1 (b + 2) z := by
  have hb_ne : b ≠ 0 := by simpa using hb0 0
  have hb1_ne : b + 1 ≠ 0 := by simpa using hb0 1
  have hb1 : ∀ n : ℕ, b + 1 + n ≠ 0 := fun n ↦ by
    rw [show b + 1 + (n : ℂ) = b + ((n + 1 : ℕ) : ℂ) by push_cast; ring]; exact hb0 (n + 1)
  have hb2 : ∀ n : ℕ, b + 2 + n ≠ 0 := fun n ↦ by
    rw [show b + 2 + (n : ℂ) = b + ((n + 2 : ℕ) : ℂ) by push_cast; ring]; exact hb0 (n + 2)
  have hG1 : Complex.Gamma (b + 1) = b * Complex.Gamma b := Complex.Gamma_add_one b hb_ne
  have hG2 : Complex.Gamma (b + 2) = (b + 1) * (b * Complex.Gamma b) := by
    rw [show b + 2 = (b + 1) + 1 by ring, Complex.Gamma_add_one (b + 1) hb1_ne, hG1]
  rw [Complex.hypergeometric0F1_eq_Gamma_mul_regularizedHGFun hb0 z,
    Complex.hypergeometric0F1_eq_Gamma_mul_regularizedHGFun hb1 z,
    Complex.hypergeometric0F1_eq_Gamma_mul_regularizedHGFun hb2 z,
    Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul b z, hG1, hG2]
  field_simp [hb_ne, hb1_ne]

private noncomputable def hg0F1 (b t : ℝ) : ℝ :=
  (Complex.hypergeometric0F1 (b : ℂ) (-4 * (t : ℂ) ^ 3 / 9)).re
private lemma hg0F1_zero (b : ℝ) : hg0F1 b 0 = 1 := by simp [hg0F1]
private lemma hg0F1_four_thirds_eq : hg0F1 (4 / 3) =
    fun s : ℝ ↦ (Complex.hypergeometric0F1 (4 / 3) (-4 * (s : ℂ) ^ 3 / 9)).re := by
  ext s; simp only [hg0F1]; norm_num
private lemma hasDerivAt_hg0F1 {b : ℝ} (hb : 0 < b) (t : ℝ) :
    HasDerivAt (hg0F1 b) (-4 * t ^ 2 / (3 * b) * hg0F1 (b + 1) t) t := by
  have hbC := pos_ofReal_add_nat_ne_zero hb
  have harg : HasDerivAt (fun w : ℂ ↦ -4 * w ^ 3 / 9) (-4 * (t : ℂ) ^ 2 / 3) (t : ℂ) := by
    convert ((hasDerivAt_pow 3 (t : ℂ)).const_mul (-4)).div_const (9 : ℂ) using 1; ring
  refine (((Complex.hasDerivAt_hypergeometric0F1 hbC (-4 * (t : ℂ) ^ 3 / 9)).comp
    (t : ℂ) harg).real_of_complex).congr_deriv ?_
  have hcast : (b : ℂ)⁻¹ * Complex.hypergeometric0F1 ((b : ℂ) + 1) (-4 * (t : ℂ) ^ 3 / 9) *
      (-4 * (t : ℂ) ^ 2 / 3) = ((-4 * t ^ 2 / (3 * b) : ℝ) : ℂ) *
        Complex.hypergeometric0F1 ((b + 1 : ℝ) : ℂ) (-4 * (t : ℂ) ^ 3 / 9) := by push_cast; ring
  rw [hcast, Complex.re_ofReal_mul]; rfl
private lemma hg0F1_contiguous {b : ℝ} (hb : 0 < b) (t : ℝ) :
    hg0F1 b t = hg0F1 (b + 1) t - 4 * t ^ 3 / (9 * b * (b + 1)) * hg0F1 (b + 2) t := by
  have h := congrArg Complex.re
    (hypergeometric0F1_contiguous (pos_ofReal_add_nat_ne_zero hb) (-4 * (t : ℂ) ^ 3 / 9))
  have hcast : (-4 * (t : ℂ) ^ 3 / 9) / ((b : ℂ) * ((b : ℂ) + 1)) =
      ((-4 * t ^ 3 / (9 * b * (b + 1)) : ℝ) : ℂ) := by rw [div_div]; push_cast; ring
  rw [Complex.add_re, hcast, Complex.re_ofReal_mul] at h
  simpa only [hg0F1, Nat.cast_ofNat, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_ofNat, sub_eq_add_neg, neg_mul, neg_div] using h

private noncomputable def ex5U1 (t : ℝ) : ℝ := hg0F1 (2 / 3) t
private noncomputable def ex5U0 (t : ℝ) : ℝ := t * hg0F1 (4 / 3) t
private lemma hasDerivAt_ex5U1 (t : ℝ) : HasDerivAt ex5U1 (-2 * t ^ 2 * hg0F1 (5 / 3) t) t :=
  (hasDerivAt_hg0F1 (by norm_num : (0 : ℝ) < 2 / 3) t).congr_deriv
    (by rw [show (2 / 3 : ℝ) + 1 = 5 / 3 by norm_num]; ring)
private lemma hasDerivAt_deriv_ex5U1 (t : ℝ) : HasDerivAt (deriv ex5U1) (-4 * t * ex5U1 t) t := by
  rw [show deriv ex5U1 = fun s ↦ -2 * s ^ 2 * hg0F1 (5 / 3) s from
    funext fun s ↦ (hasDerivAt_ex5U1 s).deriv]
  have hp : HasDerivAt (fun s : ℝ ↦ -2 * s ^ 2) (-4 * t) t := by
    convert (hasDerivAt_pow 2 t).const_mul (-2) using 1; ring
  refine (hp.mul (hasDerivAt_hg0F1 (by norm_num : (0 : ℝ) < 5 / 3) t)).congr_deriv ?_
  have hc := hg0F1_contiguous (b := 2 / 3) (by norm_num) t
  rw [show (2 / 3 : ℝ) + 1 = 5 / 3 by norm_num, show (2 / 3 : ℝ) + 2 = 8 / 3 by norm_num] at hc
  rw [show (5 / 3 : ℝ) + 1 = 8 / 3 by norm_num]; dsimp only [ex5U1]; linear_combination 4 * t * hc
private lemma hasDerivAt_ex5U0_expanded (t : ℝ) :
    HasDerivAt ex5U0 (hg0F1 (4 / 3) t - t ^ 3 * hg0F1 (7 / 3) t) t :=
  ((hasDerivAt_id t).mul (hasDerivAt_hg0F1 (by norm_num : (0 : ℝ) < 4 / 3) t)).congr_deriv
    (by rw [show (4 / 3 : ℝ) + 1 = 7 / 3 by norm_num, id_eq]; ring)
private lemma hasDerivAt_ex5U0 (t : ℝ) : HasDerivAt ex5U0 (hg0F1 (1 / 3) t) t := by
  refine (hasDerivAt_ex5U0_expanded t).congr_deriv ?_
  have hc := hg0F1_contiguous (b := 1 / 3) (by norm_num) t
  rw [show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num, show (1 / 3 : ℝ) + 2 = 7 / 3 by norm_num] at hc
  linarith
private lemma hasDerivAt_deriv_ex5U0 (t : ℝ) : HasDerivAt (deriv ex5U0) (-4 * t * ex5U0 t) t := by
  rw [show deriv ex5U0 = hg0F1 (1 / 3) from funext fun s ↦ (hasDerivAt_ex5U0 s).deriv]
  exact (hasDerivAt_hg0F1 (by norm_num : (0 : ℝ) < 1 / 3) t).congr_deriv
    (by rw [show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num]; dsimp only [ex5U0]; ring)
private lemma wronskian_ex5 (t : ℝ) : ex5U1 t * deriv ex5U0 t - deriv ex5U1 t * ex5U0 t = 1 := by
  let W : ℝ → ℝ := fun s ↦ ex5U1 s * deriv ex5U0 s - deriv ex5U1 s * ex5U0 s
  have hW (s : ℝ) : HasDerivAt W 0 s :=
    (((hasDerivAt_ex5U1 s).differentiableAt.hasDerivAt.mul (hasDerivAt_deriv_ex5U0 s)).sub
      ((hasDerivAt_deriv_ex5U1 s).mul
        (hasDerivAt_ex5U0 s).differentiableAt.hasDerivAt)).congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hW s).differentiableAt)
    (fun s ↦ (hW s).deriv) t 0
  dsimp only [W] at hconst
  rw [hconst, ex5U1, ex5U0, (hasDerivAt_ex5U0 0).deriv, (hasDerivAt_ex5U1 0).deriv]
  simp only [hg0F1_zero]; ring

private lemma ex5Transform_mu_eq (t : ℝ) : ex5Transform.μ t = ex5U1 t - 2 * ex5U0 t := by
  simp only [ex5Transform_mu, ex5U1, ex5U0, hg0F1]; push_cast; ring
private lemma hasDerivAt_ex5Transform_mu (t : ℝ) :
    HasDerivAt ex5Transform.μ (deriv ex5U1 t - 2 * deriv ex5U0 t) t := by
  rw [funext ex5Transform_mu_eq]
  exact (hasDerivAt_ex5U1 t).differentiableAt.hasDerivAt.sub
    ((hasDerivAt_ex5U0 t).differentiableAt.hasDerivAt.const_mul 2)
private lemma hasDerivAt_deriv_ex5Transform_mu (t : ℝ) :
    HasDerivAt (deriv ex5Transform.μ) (-4 * t * ex5Transform.μ t) t := by
  rw [show deriv ex5Transform.μ = fun s ↦ deriv ex5U1 s - 2 * deriv ex5U0 s from
    funext fun s ↦ (hasDerivAt_ex5Transform_mu s).deriv, ex5Transform_mu_eq]
  exact ((hasDerivAt_deriv_ex5U1 t).sub
    ((hasDerivAt_deriv_ex5U0 t).const_mul 2)).congr_deriv (by ring)

/-- Wronskian logarithmic-derivative identity simplifying `ex5Transform.α t` to
`1 / 4 + deriv ex5Transform.μ t / (8 * ex5Transform.μ t)` whenever `t ≠ 0`,
`ex5Transform.μ t ≠ 0`, and `(₀F₁(4/3, -4 t³ / 9)).re ≠ 0`. -/
theorem ex5Transform_alpha_eq_logDeriv {t : ℝ} (ht : t ≠ 0) (hμ : ex5Transform.μ t ≠ 0)
    (hF : (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re ≠ 0) :
    ex5Transform.α t = 1 / 4 + deriv ex5Transform.μ t / (8 * ex5Transform.μ t) := by
  have hF' : hg0F1 (4 / 3) t ≠ 0 := by rw [hg0F1_four_thirds_eq]; exact hF
  have hu0_ne : ex5U0 t ≠ 0 := mul_ne_zero ht hF'
  have hden : -8 * t * ex5U1 t * hg0F1 (4 / 3) t + 16 * t ^ 2 * (hg0F1 (4 / 3) t) ^ 2 =
      -8 * ex5U0 t * ex5Transform.μ t := by rw [ex5Transform_mu_eq]; dsimp only [ex5U0]; ring
  rw [ex5Transform_alpha]
  simp only [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by norm_num,
    show (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) by norm_num,
    show (7 / 3 : ℂ) = ((7 / 3 : ℝ) : ℂ) by norm_num]
  change 1 / 4 + 1 / (8 * t) +
      1 / (-8 * t * ex5U1 t * hg0F1 (4 / 3) t + 16 * t ^ 2 * (hg0F1 (4 / 3) t) ^ 2) -
      t ^ 2 * hg0F1 (7 / 3) t / (8 * hg0F1 (4 / 3) t) =
    1 / 4 + deriv ex5Transform.μ t / (8 * ex5Transform.μ t)
  rw [hden, (hasDerivAt_ex5Transform_mu t).deriv]
  have hnum : (hg0F1 (4 / 3) t - t ^ 3 * hg0F1 (7 / 3) t) * ex5Transform.μ t - 1 =
      ex5U0 t * (deriv ex5U1 t - 2 * deriv ex5U0 t) := by
    rw [← (hasDerivAt_ex5U0_expanded t).deriv, ex5Transform_mu_eq]
    linear_combination wronskian_ex5 t
  have hlhs : 1 / 4 + 1 / (8 * t) + 1 / (-8 * ex5U0 t * ex5Transform.μ t) -
      t ^ 2 * hg0F1 (7 / 3) t / (8 * hg0F1 (4 / 3) t) = 1 / 4 +
      ((hg0F1 (4 / 3) t - t ^ 3 * hg0F1 (7 / 3) t) * ex5Transform.μ t - 1) /
        (8 * ex5U0 t * ex5Transform.μ t) := by
    dsimp only [ex5U0]; field_simp [ht, hF', hμ]; ring
  rw [hlhs, hnum]; field_simp [hu0_ne, hμ]

/-- Initial values of `ex5Transform` at `t = 0`: `β(0) = 1`, `γ(0) = 0`, `δ(0) = 1`,
`ε(0) = 0`, `κ(0) = 0`, and `μ(0) = 1`. -/
theorem ex5Transform_initial_values :
    ex5Transform.β 0 = 1 ∧ ex5Transform.γ 0 = 0 ∧ ex5Transform.δ 0 = 1 ∧
      ex5Transform.ε 0 = 0 ∧ ex5Transform.κ 0 = 0 ∧ ex5Transform.μ 0 = 1 := by simp

/-- Punctured-neighborhood initial-value limit `ex5Transform.α t → 0` along `𝓝[≠] 0`. -/
theorem tendsto_ex5Transform_alpha_zero : Tendsto ex5Transform.α (𝓝[≠] 0) (𝓝 0) := by
  have hμ_cont : ContinuousAt ex5Transform.μ 0 := (hasDerivAt_ex5Transform_mu 0).continuousAt
  have hμ'_cont : ContinuousAt (deriv ex5Transform.μ) 0 :=
    (hasDerivAt_deriv_ex5Transform_mu 0).continuousAt
  have hF_cont : ContinuousAt (fun s : ℝ ↦
      (Complex.hypergeometric0F1 (4 / 3) (-4 * (s : ℂ) ^ 3 / 9)).re) 0 :=
    hg0F1_four_thirds_eq ▸ (hasDerivAt_hg0F1 (by norm_num : (0 : ℝ) < 4 / 3) 0).continuousAt
  have hμ0 : ex5Transform.μ 0 = 1 := by simp
  have hμ'0 : deriv ex5Transform.μ 0 = -2 := by
    rw [(hasDerivAt_ex5Transform_mu 0).deriv, (hasDerivAt_ex5U1 0).deriv,
      (hasDerivAt_ex5U0 0).deriv]; simp only [hg0F1_zero]; ring
  have hc : ContinuousAt (fun s ↦ 1 / 4 + deriv ex5Transform.μ s / (8 * ex5Transform.μ s)) 0 :=
    continuousAt_const.add (hμ'_cont.div (continuousAt_const.mul hμ_cont) (by rw [hμ0]; norm_num))
  have hlim : Tendsto (fun s ↦ 1 / 4 + deriv ex5Transform.μ s / (8 * ex5Transform.μ s))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa only [hμ0, hμ'0, mul_one, show (1 : ℝ) / 4 + -2 / 8 = 0 by norm_num] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hμ_cont.eventually_ne (by rw [hμ0]; exact one_ne_zero)),
    mem_nhdsWithin_of_mem_nhds (hF_cont.eventually_ne
      (by simp : (Complex.hypergeometric0F1 (4 / 3) (-4 * ((0 : ℝ) : ℂ) ^ 3 / 9)).re ≠ 0))]
    with s hs hμs hFs
  exact (ex5Transform_alpha_eq_logDeriv hs hμs hFs).symm

/-- `ex5Transform` satisfies the 1D Riccati ODE system for `ex5Coeffs` with `l₀ = -1` at every
`t ≠ 0` where `ex5Transform.μ t ≠ 0` and `(₀F₁(4/3, -4 t³ / 9)).re ≠ 0`. -/
theorem isRiccatiSolution1D_ex5 {t : ℝ} (ht : t ≠ 0) (hμ : ex5Transform.μ t ≠ 0)
    (hF : (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re ≠ 0) :
    IsRiccatiSolution1D ex5Coeffs ex5Transform (-1) t := by
  have hμ_hd : HasDerivAt ex5Transform.μ (deriv ex5Transform.μ t) t :=
    (hasDerivAt_ex5Transform_mu t).differentiableAt.hasDerivAt
  have hμ'_hd := hasDerivAt_deriv_ex5Transform_mu t
  have hF_cont : ContinuousAt (fun s : ℝ ↦
      (Complex.hypergeometric0F1 (4 / 3) (-4 * (s : ℂ) ^ 3 / 9)).re) t :=
    hg0F1_four_thirds_eq ▸ (hasDerivAt_hg0F1 (by norm_num : (0 : ℝ) < 4 / 3) t).continuousAt
  have hα_ev : ex5Transform.α =ᶠ[𝓝 t]
      fun s ↦ 1 / 4 + deriv ex5Transform.μ s / (8 * ex5Transform.μ s) := by
    filter_upwards [eventually_ne_nhds ht, hμ_hd.continuousAt.eventually_ne hμ,
      hF_cont.eventually_ne hF] with s hs hμs hFs
    exact ex5Transform_alpha_eq_logDeriv hs hμs hFs
  have hα_hd := ((hasDerivAt_const t (1 / 4 : ℝ)).add
    (hμ'_hd.div (hμ_hd.const_mul 8) (mul_ne_zero (by norm_num) hμ))).congr_of_eventuallyEq hα_ev
  have hβ_hd : HasDerivAt ex5Transform.β (-deriv ex5Transform.μ t / (ex5Transform.μ t) ^ 2) t :=
    (show ex5Transform.β = fun s ↦ (ex5Transform.μ s)⁻¹ from funext fun _ ↦ by simp [one_div]) ▸
      (hμ_hd.inv hμ).congr_deriv (by ring)
  have hδ_hd : HasDerivAt ex5Transform.δ (-deriv ex5Transform.μ t / (ex5Transform.μ t) ^ 2) t :=
    hβ_hd
  have hγ_eq : ex5Transform.γ = fun s ↦ 2 * ex5U0 s / ex5Transform.μ s := funext fun s ↦ by
    rw [ex5Transform_gamma, ← ex5Transform_mu]; simp only [ex5U0, hg0F1]; norm_num; ring
  have hγ_hd : HasDerivAt ex5Transform.γ (2 / (ex5Transform.μ t) ^ 2) t := by
    rw [hγ_eq]
    refine (((hasDerivAt_ex5U0 t).differentiableAt.hasDerivAt.const_mul 2).div
      hμ_hd hμ).congr_deriv ?_
    rw [ex5Transform_mu_eq t, (hasDerivAt_ex5Transform_mu t).deriv]
    have hμ_ne : ex5U1 t - 2 * ex5U0 t ≠ 0 := ex5Transform_mu_eq t ▸ hμ
    field_simp [hμ_ne]; linarith [wronskian_ex5 t]
  have hε_hd : HasDerivAt ex5Transform.ε (-4 / (ex5Transform.μ t) ^ 2) t :=
    (show ex5Transform.ε = fun s ↦ -2 * ex5Transform.γ s from
      funext fun s ↦ by simp only [ex5Transform_epsilon, ex5Transform_gamma]; ring) ▸
      (hγ_hd.const_mul (-2)).congr_deriv (by ring)
  have hκ_hd : HasDerivAt ex5Transform.κ (-2 / (ex5Transform.μ t) ^ 2) t :=
    (show ex5Transform.κ = fun s ↦ -ex5Transform.γ s from
      funext fun s ↦ by simp only [ex5Transform_kappa, ex5Transform_gamma]; ring) ▸
      hγ_hd.neg.congr_deriv (by ring)
  have hβ_val : ex5Transform.β t = 1 / ex5Transform.μ t := rfl
  have hδ_val : ex5Transform.δ t = 1 / ex5Transform.μ t := rfl
  rw [isRiccatiSolution1D_iff]
  refine ⟨hα_hd.differentiableAt, hβ_hd.differentiableAt, hγ_hd.differentiableAt,
    hδ_hd.differentiableAt, hε_hd.differentiableAt, hκ_hd.differentiableAt,
    hμ_hd.differentiableAt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [hα_hd.deriv, hβ_hd.deriv, hγ_hd.deriv, hδ_hd.deriv, hε_hd.deriv, hκ_hd.deriv,
      ex5Transform_alpha_eq_logDeriv ht hμ hF, hβ_val, hδ_val, ex5Coeffs_a, ex5Coeffs_b,
      ex5Coeffs_c, ex5Coeffs_d, ex5Coeffs_f, ex5Coeffs_g]
    field_simp [hμ]; ring

/-- For `(a₃, b₃) ≠ (0, 0)`, the confluent hypergeometric modulation `ex5Transform` applied to
`(manakovDark C₀ e E, manakovBright C₀ e E a₃ b₃)` solves the cubic VCNLS system `ex5Coeffs` at
every `(x, t)` with `t ≠ 0`, `0 < ex5Transform.μ t`, and `(₀F₁(4/3, -4 t³ / 9)).re ≠ 0`. -/
theorem solvesVCNLS1D_ex5 {C₀ e E a₃ b₃ x t : ℝ} (hab : a₃ ^ 2 + b₃ ^ 2 ≠ 0) (ht : t ≠ 0)
    (hμ : 0 < ex5Transform.μ t)
    (hF : (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re ≠ 0) :
    SolvesVCNLS1D ex5Coeffs (ex5Transform.apply (manakovDark C₀ e E))
      (ex5Transform.apply (manakovBright C₀ e E a₃ b₃)) x t := by
  refine solvesVCNLS1D_darkBright ex5Coeffs_s (isRiccatiSolution1D_ex5 ht hμ.ne' hF) hμ ?_ hab
  rw [ex5Coeffs_h, ex5Coeffs_a, ex5Transform_beta, ← ex5Transform_mu]; field_simp [hμ.ne']; ring

/-- Punctured-neighborhood non-vacuity around `t = 0`: there exists `δ > 0` such that on
`(-δ, δ) \ {0}`, both `0 < ex5Transform.μ t` and `(₀F₁(4/3, -4 t³ / 9)).re ≠ 0` hold. -/
theorem exists_nhds_zero_ex5_domain :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (-δ) δ, t ≠ 0 →
      0 < ex5Transform.μ t ∧
        (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re ≠ 0 := by
  have hμ_cont : ContinuousAt ex5Transform.μ 0 := (hasDerivAt_ex5Transform_mu 0).continuousAt
  have hF_cont : ContinuousAt (fun s : ℝ ↦
      (Complex.hypergeometric0F1 (4 / 3) (-4 * (s : ℂ) ^ 3 / 9)).re) 0 :=
    hg0F1_four_thirds_eq ▸ (hasDerivAt_hg0F1 (by norm_num : (0 : ℝ) < 4 / 3) 0).continuousAt
  have hμ_ev : ∀ᶠ (t : ℝ) in 𝓝 (0 : ℝ), 0 < ex5Transform.μ t :=
    hμ_cont.eventually (Ioi_mem_nhds (by simp : (0 : ℝ) < ex5Transform.μ 0))
  have hF_ev : ∀ᶠ (t : ℝ) in 𝓝 (0 : ℝ),
      (Complex.hypergeometric0F1 (4 / 3) (-4 * (t : ℂ) ^ 3 / 9)).re ≠ 0 :=
    hF_cont.eventually_ne
      (by simp : (Complex.hypergeometric0F1 (4 / 3) (-4 * ((0 : ℝ) : ℂ) ^ 3 / 9)).re ≠ 0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hμ_ev.and hF_ev)
  exact ⟨δ, hδ, fun t ht _ ↦ hball (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨ht.1, ht.2⟩)⟩

/-- Concrete non-vacuity of `solvesVCNLS1D_ex5`: there exists `δ > 0` such that for every
`t ∈ (-δ, δ)` with `t ≠ 0` and every `x : ℝ`, the confluent hypergeometric dark-bright pair
solves `ex5Coeffs` at `(x, t)`. -/
theorem exists_nhds_zero_solvesVCNLS1D_ex5 {C₀ e E a₃ b₃ : ℝ} (hab : a₃ ^ 2 + b₃ ^ 2 ≠ 0) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (-δ) δ, t ≠ 0 → ∀ x : ℝ,
      SolvesVCNLS1D ex5Coeffs (ex5Transform.apply (manakovDark C₀ e E))
        (ex5Transform.apply (manakovBright C₀ e E a₃ b₃)) x t := by
  obtain ⟨δ, hδ, hdom⟩ := exists_nhds_zero_ex5_domain
  exact ⟨δ, hδ, fun t ht ht0 x ↦
    solvesVCNLS1D_ex5 hab ht0 (hdom t ht ht0).1 (hdom t ht ht0).2⟩

/-! ### 3. Periodic Dark-Bright Soliton and Bending Dynamics (`\ref{Ex6a}`–`\ref{Ex6b}`) -/

/-- Periodic trigonometric VCNLS coefficient tuple with `a(t) = 1`,
`b(t) = (sin² t - cos t) / 4`, `c(t) = -sin t`, `d(t) = sin t`, `f(t) = 0`, `g(t) = 0`,
`h(t) = -2 exp(3 - 3 cos t)`, and `s = 1`. -/
noncomputable def ex6Coeffs : VCNLSCoefficients1D where
  a _ := 1; b t := (Real.sin t ^ 2 - Real.cos t) / 4; c t := -Real.sin t; d := Real.sin
  f _ := 0; g _ := 0; h t := -2 * Real.exp (3 - 3 * Real.cos t); s := 1

@[simp] theorem ex6Coeffs_a (t : ℝ) : ex6Coeffs.a t = 1 := (rfl)
@[simp] theorem ex6Coeffs_b (t : ℝ) : ex6Coeffs.b t = (Real.sin t ^ 2 - Real.cos t) / 4 := (rfl)
@[simp] theorem ex6Coeffs_c (t : ℝ) : ex6Coeffs.c t = -Real.sin t := (rfl)
@[simp] theorem ex6Coeffs_d (t : ℝ) : ex6Coeffs.d t = Real.sin t := (rfl)
@[simp] theorem ex6Coeffs_f (t : ℝ) : ex6Coeffs.f t = 0 := (rfl)
@[simp] theorem ex6Coeffs_g (t : ℝ) : ex6Coeffs.g t = 0 := (rfl)
@[simp] theorem ex6Coeffs_h (t : ℝ) : ex6Coeffs.h t = -2 * Real.exp (3 - 3 * Real.cos t) := (rfl)
@[simp] theorem ex6Coeffs_s : ex6Coeffs.s = 1 := (rfl)

/-- Two-parameter bending family of similarity transformations `(α, β, γ, δ, ε, κ, μ)` for
`ex6Coeffs` parameterized by the initial phase slope `δ₀ = δ(0)` and initial center `ε₀ = ε(0)`,
with `δ(t) = δ₀`, `ε(t) = ε₀ - 2 δ₀ t`, `κ(t) = -δ₀² t`, and `μ(t) = exp(3 - 3 cos t)`. -/
noncomputable def ex6BendingTransform (δ₀ ε₀ : ℝ) : SimilarityTransform1D where
  α t := Real.sin t / 4; β _ := 1; γ t := t; δ _ := δ₀
  ε t := ε₀ - 2 * δ₀ * t; κ t := -δ₀ ^ 2 * t; μ t := Real.exp (3 - 3 * Real.cos t)

@[simp] theorem ex6BendingTransform_alpha (δ₀ ε₀ t : ℝ) :
    (ex6BendingTransform δ₀ ε₀).α t = Real.sin t / 4 := (rfl)
@[simp] theorem ex6BendingTransform_beta (δ₀ ε₀ t : ℝ) :
    (ex6BendingTransform δ₀ ε₀).β t = 1 := (rfl)
@[simp] theorem ex6BendingTransform_gamma (δ₀ ε₀ t : ℝ) :
    (ex6BendingTransform δ₀ ε₀).γ t = t := (rfl)
@[simp] theorem ex6BendingTransform_delta (δ₀ ε₀ t : ℝ) :
    (ex6BendingTransform δ₀ ε₀).δ t = δ₀ := (rfl)
@[simp] theorem ex6BendingTransform_epsilon (δ₀ ε₀ t : ℝ) :
    (ex6BendingTransform δ₀ ε₀).ε t = ε₀ - 2 * δ₀ * t := (rfl)
@[simp] theorem ex6BendingTransform_kappa (δ₀ ε₀ t : ℝ) :
    (ex6BendingTransform δ₀ ε₀).κ t = -δ₀ ^ 2 * t := (rfl)
@[simp] theorem ex6BendingTransform_mu (δ₀ ε₀ t : ℝ) :
    (ex6BendingTransform δ₀ ε₀).μ t = Real.exp (3 - 3 * Real.cos t) := (rfl)

/-- Rescaled spatial coordinate `(ex6BendingTransform δ₀ ε₀).xi x t = x + ε₀ - 2 δ₀ t`, showing
that `δ₀` controls the propagation velocity `-2 δ₀` of the soliton axis. -/
theorem ex6BendingTransform_xi (δ₀ ε₀ x t : ℝ) :
    (ex6BendingTransform δ₀ ε₀).xi x t = x + ε₀ - 2 * δ₀ * t := by
  simp [SimilarityTransform1D.xi_apply]; ring
/-- Initial values of `ex6BendingTransform δ₀ ε₀` at `t = 0`. -/
theorem ex6BendingTransform_initial_values (δ₀ ε₀ : ℝ) :
    (ex6BendingTransform δ₀ ε₀).α 0 = 0 ∧ (ex6BendingTransform δ₀ ε₀).β 0 = 1 ∧
      (ex6BendingTransform δ₀ ε₀).γ 0 = 0 ∧ (ex6BendingTransform δ₀ ε₀).δ 0 = δ₀ ∧
      (ex6BendingTransform δ₀ ε₀).ε 0 = ε₀ ∧ (ex6BendingTransform δ₀ ε₀).κ 0 = 0 ∧
      (ex6BendingTransform δ₀ ε₀).μ 0 = 1 := by simp
/-- Global strict positivity `0 < (ex6BendingTransform δ₀ ε₀).μ t` for all `t : ℝ`. -/
theorem ex6BendingTransform_mu_pos (δ₀ ε₀ t : ℝ) : 0 < (ex6BendingTransform δ₀ ε₀).μ t :=
  Real.exp_pos _

/-- Standard periodic similarity transformation `ex6BendingTransform 1 0` with `δ(0) = 1` and
`ε(0) = 0`. -/
noncomputable def ex6Transform : SimilarityTransform1D := ex6BendingTransform 1 0
/-- Unfolding equation for `ex6Transform`. -/
theorem ex6Transform_def : ex6Transform = ex6BendingTransform 1 0 := (rfl)
@[simp] theorem ex6Transform_delta (t : ℝ) : ex6Transform.δ t = 1 := (rfl)
@[simp] theorem ex6Transform_epsilon (t : ℝ) : ex6Transform.ε t = -2 * t := by
  simp [ex6Transform_def]
@[simp] theorem ex6Transform_kappa (t : ℝ) : ex6Transform.κ t = -t := by simp [ex6Transform_def]

/-- Left-bended periodic similarity transformation `ex6BendingTransform (4 / 5) (-1)`
corresponding to initial data `δ(0) = 0.8` and `ε(0) = -1`. -/
noncomputable def ex6BendLeft : SimilarityTransform1D := ex6BendingTransform (4 / 5) (-1)
/-- Unfolding equation for `ex6BendLeft`. -/
theorem ex6BendLeft_def : ex6BendLeft = ex6BendingTransform (4 / 5) (-1) := (rfl)
@[simp] theorem ex6BendLeft_delta (t : ℝ) : ex6BendLeft.δ t = 4 / 5 := (rfl)
@[simp] theorem ex6BendLeft_epsilon (t : ℝ) : ex6BendLeft.ε t = -1 - (8 / 5) * t := by
  simp only [ex6BendLeft_def, ex6BendingTransform_epsilon]; ring
@[simp] theorem ex6BendLeft_kappa (t : ℝ) : ex6BendLeft.κ t = -(16 / 25) * t := by
  simp only [ex6BendLeft_def, ex6BendingTransform_kappa]; ring

/-- Right-bended periodic similarity transformation `ex6BendingTransform (3 / 2) (-9 / 2)`
corresponding to initial data `δ(0) = 1.5` and `ε(0) = -4.5`. -/
noncomputable def ex6BendRight : SimilarityTransform1D := ex6BendingTransform (3 / 2) (-9 / 2)
/-- Unfolding equation for `ex6BendRight`. -/
theorem ex6BendRight_def : ex6BendRight = ex6BendingTransform (3 / 2) (-9 / 2) := (rfl)
@[simp] theorem ex6BendRight_delta (t : ℝ) : ex6BendRight.δ t = 3 / 2 := (rfl)
@[simp] theorem ex6BendRight_epsilon (t : ℝ) : ex6BendRight.ε t = -(9 / 2) - 3 * t := by
  simp only [ex6BendRight_def, ex6BendingTransform_epsilon]; ring
@[simp] theorem ex6BendRight_kappa (t : ℝ) : ex6BendRight.κ t = -(9 / 4) * t := by
  simp only [ex6BendRight_def, ex6BendingTransform_kappa]; ring

/-- `ex6BendingTransform δ₀ ε₀` solves the 1D Riccati system for `ex6Coeffs` with `l₀ = -1`
globally for all `δ₀, ε₀, t : ℝ`. -/
theorem isRiccatiSolution1D_ex6Bending (δ₀ ε₀ t : ℝ) :
    IsRiccatiSolution1D ex6Coeffs (ex6BendingTransform δ₀ ε₀) (-1) t := by
  have hα : HasDerivAt (ex6BendingTransform δ₀ ε₀).α (Real.cos t / 4) t :=
    (Real.hasDerivAt_sin t).div_const 4
  have hβ : HasDerivAt (ex6BendingTransform δ₀ ε₀).β 0 t := hasDerivAt_const t 1
  have hγ : HasDerivAt (ex6BendingTransform δ₀ ε₀).γ 1 t := hasDerivAt_id t
  have hδ : HasDerivAt (ex6BendingTransform δ₀ ε₀).δ 0 t := hasDerivAt_const t δ₀
  have hε : HasDerivAt (ex6BendingTransform δ₀ ε₀).ε (-2 * δ₀) t :=
    ((hasDerivAt_const t ε₀).sub ((hasDerivAt_id t).const_mul (2 * δ₀))).congr_deriv (by ring)
  have hκ : HasDerivAt (ex6BendingTransform δ₀ ε₀).κ (-δ₀ ^ 2) t :=
    ((hasDerivAt_id t).const_mul (-δ₀ ^ 2)).congr_deriv (by ring)
  have hin : HasDerivAt (fun s ↦ 3 - 3 * Real.cos s) (3 * Real.sin t) t :=
    ((hasDerivAt_const t (3 : ℝ)).sub ((Real.hasDerivAt_cos t).const_mul 3)).congr_deriv (by ring)
  have hμ : HasDerivAt (ex6BendingTransform δ₀ ε₀).μ
      (3 * Real.sin t * Real.exp (3 - 3 * Real.cos t)) t :=
    ((Real.hasDerivAt_exp _).comp t hin).congr_deriv (by ring)
  rw [isRiccatiSolution1D_iff]
  refine ⟨hα.differentiableAt, hβ.differentiableAt, hγ.differentiableAt, hδ.differentiableAt,
    hε.differentiableAt, hκ.differentiableAt, hμ.differentiableAt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [hα.deriv, hβ.deriv, hγ.deriv, hδ.deriv, hε.deriv, hκ.deriv, hμ.deriv,
      ex6Coeffs_a, ex6Coeffs_b, ex6Coeffs_c, ex6Coeffs_d, ex6Coeffs_f, ex6Coeffs_g,
      ex6BendingTransform_alpha, ex6BendingTransform_beta, ex6BendingTransform_delta,
      ex6BendingTransform_mu]
    ring

/-- For `(a₃, b₃) ≠ (0, 0)`, the two-parameter bending dark-bright pair associated with
`ex6BendingTransform δ₀ ε₀` solves the periodic VCNLS system `ex6Coeffs` globally for all
`δ₀, ε₀, x, t : ℝ`. -/
theorem solvesVCNLS1D_ex6Bending {C₀ e E a₃ b₃ : ℝ} (hab : a₃ ^ 2 + b₃ ^ 2 ≠ 0)
    (δ₀ ε₀ x t : ℝ) :
    SolvesVCNLS1D ex6Coeffs ((ex6BendingTransform δ₀ ε₀).apply (manakovDark C₀ e E))
      ((ex6BendingTransform δ₀ ε₀).apply (manakovBright C₀ e E a₃ b₃)) x t :=
  solvesVCNLS1D_darkBright ex6Coeffs_s (isRiccatiSolution1D_ex6Bending δ₀ ε₀ t)
    (ex6BendingTransform_mu_pos δ₀ ε₀ t) (by simp) hab
/-- `ex6Transform` solves the 1D Riccati system for `ex6Coeffs` with `l₀ = -1` for all `t : ℝ`. -/
theorem isRiccatiSolution1D_ex6 (t : ℝ) :
    IsRiccatiSolution1D ex6Coeffs ex6Transform (-1) t :=
  isRiccatiSolution1D_ex6Bending 1 0 t
/-- For `(a₃, b₃) ≠ (0, 0)`, `ex6Transform` applied to `(manakovDark C₀ e E, manakovBright ...)`
solves `ex6Coeffs` globally for all `x, t : ℝ`. -/
theorem solvesVCNLS1D_ex6 {C₀ e E a₃ b₃ : ℝ} (hab : a₃ ^ 2 + b₃ ^ 2 ≠ 0) (x t : ℝ) :
    SolvesVCNLS1D ex6Coeffs (ex6Transform.apply (manakovDark C₀ e E))
      (ex6Transform.apply (manakovBright C₀ e E a₃ b₃)) x t :=
  solvesVCNLS1D_ex6Bending hab 1 0 x t
/-- Left-bended specialization `ex6BendLeft` (`δ(0) = 4 / 5`, `ε(0) = -1`) solves the 1D Riccati
system for `ex6Coeffs` with `l₀ = -1` for all `t : ℝ`. -/
theorem isRiccatiSolution1D_ex6BendLeft (t : ℝ) :
    IsRiccatiSolution1D ex6Coeffs ex6BendLeft (-1) t :=
  isRiccatiSolution1D_ex6Bending (4 / 5) (-1) t
/-- Left-bended dark-bright soliton solution of `ex6Coeffs` for `δ(0) = 4 / 5` and `ε(0) = -1`
globally on `ℝ × ℝ`. -/
theorem solvesVCNLS1D_ex6BendLeft {C₀ e E a₃ b₃ : ℝ} (hab : a₃ ^ 2 + b₃ ^ 2 ≠ 0) (x t : ℝ) :
    SolvesVCNLS1D ex6Coeffs (ex6BendLeft.apply (manakovDark C₀ e E))
      (ex6BendLeft.apply (manakovBright C₀ e E a₃ b₃)) x t :=
  solvesVCNLS1D_ex6Bending hab (4 / 5) (-1) x t
/-- Right-bended specialization `ex6BendRight` (`δ(0) = 3 / 2`, `ε(0) = -9 / 2`) solves the 1D
Riccati system for `ex6Coeffs` with `l₀ = -1` for all `t : ℝ`. -/
theorem isRiccatiSolution1D_ex6BendRight (t : ℝ) :
    IsRiccatiSolution1D ex6Coeffs ex6BendRight (-1) t :=
  isRiccatiSolution1D_ex6Bending (3 / 2) (-9 / 2) t
/-- Right-bended dark-bright soliton solution of `ex6Coeffs` for `δ(0) = 3 / 2` and
`ε(0) = -9 / 2` globally on `ℝ × ℝ`. -/
theorem solvesVCNLS1D_ex6BendRight {C₀ e E a₃ b₃ : ℝ} (hab : a₃ ^ 2 + b₃ ^ 2 ≠ 0) (x t : ℝ) :
    SolvesVCNLS1D ex6Coeffs (ex6BendRight.apply (manakovDark C₀ e E))
      (ex6BendRight.apply (manakovBright C₀ e E a₃ b₃)) x t :=
  solvesVCNLS1D_ex6Bending hab (3 / 2) (-9 / 2) x t
/-- Concrete global periodic dark-bright soliton solution of `ex6Coeffs` for the benchmark
parameter choice `C₀ = 2`, `e = -1`, `a₃ = -1`, `b₃ = 1`, and
`E = manakovDarkBrightShift 2 (-1) 1`. -/
theorem solvesVCNLS1D_ex6_fig6 (x t : ℝ) :
    SolvesVCNLS1D ex6Coeffs
      (ex6Transform.apply (manakovDark 2 (-1) (manakovDarkBrightShift 2 (-1) 1)))
      (ex6Transform.apply (manakovBright 2 (-1) (manakovDarkBrightShift 2 (-1) 1) (-1) 1)) x t :=
  solvesVCNLS1D_ex6 (by norm_num) x t

end Papers.arxiv_2310_14440
