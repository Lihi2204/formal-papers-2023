module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crampé, Julien Gaboriaud, Loïc
   Poulain d’Andecy, Luc Vinet, "Matrix elements of SO(3) in sl3 representations as bispectral
   multivariate functions", arXiv:2308.12809, https://arxiv.org/abs/2308.12809, DOI:
   https://doi.org/10.1063/5.0173787. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12809.Defs
public import Papers.arxiv_2308_12809.GTBasis
public import Papers.arxiv_2308_12809.KrawtchoukRot
public import Papers.arxiv_2308_12809.KrawtchoukProps
public import Papers.arxiv_2308_12809.RacahRot
public import Papers.arxiv_2308_12809.RacahRotProps
public import Papers.arxiv_2308_12809.Centralizer
public import Papers.arxiv_2308_12809.CentralizerBasis
public import Papers.arxiv_2308_12809.RacahRelations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 7 Particular Examples and Joint-Hypothesis Non-Vacuity Witnesses (`arXiv:2308.12809v2`)

Formalizes Section 7 of Crampé–Gaboriaud–Poulain d'Andecy–Vinet
(`rotation-su3_v2.tex`, lines 1095–1235) under standard Lean axioms,
together with unconditional non-degenerate joint-hypothesis witnesses for the paper's main theorems:

* **Subsection 7.1 (Bivariate Griffiths–Krawtchouk polynomials)**: defines the repaired prefactor
  `symGriffithsF` and the paper's printed prefactor `symGriffithsFPaper`, proves the sharp repaired
  Theorem `theo:symmetric` (`theo_symmetric`, `eq:krawtchouk_griffiths`), and proves a concrete
  counterexample (`theo_symmetric_paper_counterexample`) refuting the three printed factorial
  discrepancies in `f_ℓ` (lines 1133–1138).
* **Subsection 7.2 (Bivariate hybrid Krawtchouk–Racah functions)**: proves the rotation identity
  `rotZ η * rotT = eulerRot (η + π/2) (π/2) (-π/2)`, constructs `hybridMat w η = τ ρ_η`, proves its
  intertwining and weighted orthogonality, proves the exact Proposition (lines 1177–1203) in both
  explicitly guarded (`prop_hybrid_KR`) and unguarded (`prop_hybrid_KR_unguarded`) forms (confirming
  that the paper's line-610 truncation convention makes the proposition valid as stated), defines
  `hybridKR` (`eq:hybrid_KR`), proves the exact parameter dictionary `hybridMat_eq_hybridKR`, and
  proves the recurrence and difference support relations for `g = e₁₁`, `g = e₂₁ e₁₂`, and `g = J`.
* **Non-vacuity witnesses**: `nonvacuity_witness_general`, `nonvacuity_witness_symmetric`, and
  `nonvacuity_witness_centralizer`.
-/

namespace Papers.arxiv_2308_12809

open scoped Matrix BigOperators
open Matrix Finset
open Sl3GTPattern (l11_def l21_def l22_def)
open Sl3Weight (l31_def l32_def l33_def)

public section
noncomputable section

/-! ### Local Helpers -/

private theorem d21_22_eq {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    Λ.d21_22 = Λ.k21 + (w.b - Λ.k22) := rfl

private theorem d21_11_eq {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    Λ.d21_11 = Λ.k21 + (w.b - Λ.k22) - Λ.k11 := rfl

private theorem d31_21_eq {w : Sl3Weight} (Λ : Sl3GTPattern w) : Λ.d31_21 = w.a - Λ.k21 := rfl

private theorem d32_22_eq {w : Sl3Weight} (Λ : Sl3GTPattern w) : Λ.d32_22 = w.b - Λ.k22 := rfl

private theorem ite_t {α : Type*} {P : Prop} [Decidable P] (h : P) {x y : α} :
    (if P then x else y) = x := ite_eq_left_iff.mpr fun hn => absurd h hn

private theorem ite_f {α : Type*} {P : Prop} [Decidable P] (hn : ¬P) {x y : α} :
    (if P then x else y) = y := ite_eq_right_iff.mpr fun h => absurd h hn

private theorem dite_t {α : Type*} {P : Prop} [Decidable P] (h : P) (f : P → α) (g : ¬P → α) :
    (if h' : P then f h' else g h') = f h := by split_ifs; rfl

private theorem dite_f {α : Type*} {P : Prop} [Decidable P] (hn : ¬P) (f : P → α) (g : ¬P → α) :
    (if h' : P then f h' else g h') = g hn := by split_ifs; rfl

private theorem fact_ne_zero (n : ℕ) : (n.factorial : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private theorem isWeightedOrthogonal_mul {w : Sl3Weight}
    {M₁ M₂ : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ}
    (h₁ : IsWeightedOrthogonal w M₁) (h₂ : IsWeightedOrthogonal w M₂) :
    IsWeightedOrthogonal w (M₁ * M₂) := by
  rw [isWeightedOrthogonal_iff_weightedStar_mul] at h₁ h₂ ⊢
  rw [weightedStar_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (weightedStar w M₁), h₁,
    Matrix.one_mul, h₂]

private theorem gtNormSq_sym (w : Sl3Weight) (hw : w.IsSymmetric) (Λ : Sl3GTPattern w) :
    gtNormSq w Λ =
      (((Λ.k21 - Λ.k11).factorial : ℝ) * ((w.a - Λ.k21).factorial : ℝ) *
        ((w.a + 1).factorial : ℝ) ^ 2 * (w.a.factorial : ℝ) * (Λ.k21.factorial : ℝ) ^ 2) /
        (Λ.k11.factorial : ℝ) := by
  have hb0 : w.b = 0 := (Sl3Weight.isSymmetric_iff w).mp hw
  have hk22 : Λ.k22 = 0 := Nat.eq_zero_of_le_zero (hb0 ▸ Λ.hk22)
  rw [gtNormSq_def]
  simp only [d21_11_eq, d21_22_eq, d31_21_eq, d32_22_eq,
    hb0, hk22, Nat.sub_zero, Nat.add_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
    Nat.factorial_succ Λ.k21]
  push_cast
  field_simp [show ((Λ.k21 : ℝ) + 1) ≠ 0 by positivity, fact_ne_zero Λ.k11]

private theorem tauInvMat_sym (w : Sl3Weight) (hw : w.IsSymmetric) (Λ₁ Λ₂ : Sl3GTPattern w) :
    tauInvMat w Λ₁ Λ₂ =
      if Λ₁.k11 = Λ₂.k11 ∧ Λ₁.k21 + Λ₂.k21 = Λ₁.k11 + w.a then
        (-1 : ℝ) ^ (-(Λ₁.k21 : ℤ)) * (((w.a + Λ₁.k11 - Λ₁.k21).factorial : ℝ) /
          (Λ₁.k21.factorial : ℝ))
      else 0 := by
  have hb0 : w.b = 0 := (Sl3Weight.isSymmetric_iff w).mp hw
  have hk22_1 : Λ₁.k22 = 0 := Nat.eq_zero_of_le_zero (hb0 ▸ Λ₁.hk22)
  have hk22_2 : Λ₂.k22 = 0 := Nat.eq_zero_of_le_zero (hb0 ▸ Λ₂.hk22)
  have hcond : (Λ₂.l11 = Λ₁.l11 ∧ Λ₁.l21 + 2 * w.l32 = Λ₂.l11 - Λ₂.l21 ∧
      Λ₂.l22 = w.l32 ∧ Λ₁.l22 = w.l32) ↔
      (Λ₁.k11 = Λ₂.k11 ∧ Λ₁.k21 + Λ₂.k21 = Λ₁.k11 + w.a) := by
    simp only [l11_def, l21_def, l22_def, l32_def, l33_def, hb0, hk22_1, hk22_2]
    push_cast
    constructor
    · rintro ⟨h1, h2, _, _⟩
      exact ⟨Nat.cast_injective (R := ℝ) (by linarith),
        Nat.cast_injective (R := ℝ) (by push_cast; linarith)⟩
    · rintro ⟨h1, h2⟩
      have h1r : (Λ₁.k11 : ℝ) = Λ₂.k11 := by exact_mod_cast h1
      have h2r : (Λ₁.k21 : ℝ) + Λ₂.k21 = Λ₁.k11 + w.a := by exact_mod_cast h2
      exact ⟨by linarith, by linarith, by ring, by ring⟩
  rw [tauInvMat_def, coro_symmetric_racah_1row w hw Λ₂ Λ₁]
  by_cases h : Λ₁.k11 = Λ₂.k11 ∧ Λ₁.k21 + Λ₂.k21 = Λ₁.k11 + w.a
  · rw [ite_t (hcond.mpr h), ite_t h, gtNormSq_sym w hw Λ₂, gtNormSq_sym w hw Λ₁]
    have h1 := Λ₁.hk21; have h2 := Λ₂.hk21
    have h3 : Λ₁.k11 ≤ Λ₁.k21 := by have := Λ₁.hk11; omega
    have h4 : Λ₂.k11 ≤ Λ₂.k21 := by have := Λ₂.hk11; omega
    have heq1 : Λ₂.k21 - Λ₂.k11 = w.a - Λ₁.k21 := by omega
    have heq2 : w.a - Λ₂.k21 = Λ₁.k21 - Λ₁.k11 := by omega
    have heq3 : Λ₂.k21 = w.a + Λ₁.k11 - Λ₁.k21 := by omega
    rw [heq1, heq2, ← h.1, heq3]
    field_simp [fact_ne_zero (w.a - Λ₁.k21), fact_ne_zero (Λ₁.k21 - Λ₁.k11),
      fact_ne_zero (w.a + 1), fact_ne_zero w.a, fact_ne_zero Λ₁.k21,
      fact_ne_zero (w.a + Λ₁.k11 - Λ₁.k21), fact_ne_zero Λ₁.k11]
  · rw [ite_f (mt hcond.mp h), ite_f h, mul_zero]

private theorem tauMat_sym_k (w : Sl3Weight) (hw : w.IsSymmetric) (Λ₃ Λ₄ : Sl3GTPattern w) :
    tauMat w Λ₃ Λ₄ =
      if Λ₃.k11 = Λ₄.k11 ∧ Λ₄.k21 + Λ₃.k21 = Λ₃.k11 + w.a then
        (-1 : ℝ) ^ (-(Λ₄.k21 : ℤ)) * ((Λ₄.k21.factorial : ℝ) /
          ((w.a + Λ₄.k11 - Λ₄.k21).factorial : ℝ))
      else 0 := by
  have hb0 : w.b = 0 := (Sl3Weight.isSymmetric_iff w).mp hw
  have hk22_3 : Λ₃.k22 = 0 := Nat.eq_zero_of_le_zero (hb0 ▸ Λ₃.hk22)
  have hk22_4 : Λ₄.k22 = 0 := Nat.eq_zero_of_le_zero (hb0 ▸ Λ₄.hk22)
  rw [coro_symmetric_racah_1row w hw Λ₃ Λ₄]
  have hcond : (Λ₃.l11 = Λ₄.l11 ∧ Λ₄.l21 + 2 * w.l32 = Λ₃.l11 - Λ₃.l21 ∧
      Λ₃.l22 = w.l32 ∧ Λ₄.l22 = w.l32) ↔
      (Λ₃.k11 = Λ₄.k11 ∧ Λ₄.k21 + Λ₃.k21 = Λ₃.k11 + w.a) := by
    simp only [l11_def, l21_def, l22_def, l32_def, l33_def, hb0, hk22_3, hk22_4]
    push_cast
    constructor
    · rintro ⟨h1, h2, _, _⟩
      exact ⟨Nat.cast_injective (R := ℝ) (by linarith),
        Nat.cast_injective (R := ℝ) (by push_cast; linarith)⟩
    · rintro ⟨h1, h2⟩
      have h1r : (Λ₃.k11 : ℝ) = Λ₄.k11 := by exact_mod_cast h1
      have h2r : (Λ₄.k21 : ℝ) + Λ₃.k21 = Λ₃.k11 + w.a := by exact_mod_cast h2
      exact ⟨by linarith, by linarith, by ring, by ring⟩
  by_cases h : Λ₃.k11 = Λ₄.k11 ∧ Λ₄.k21 + Λ₃.k21 = Λ₃.k11 + w.a
  · rw [ite_t (hcond.mpr h), ite_t h]
  · rw [ite_f (mt hcond.mp h), ite_f h]

/-! ### Subsection 7.1: Bivariate Krawtchouk Polynomials of Griffiths Type -/

/-- Repaired prefactor `f_ℓ(λ₂₁, λ₁₁, λ'₂₁, λ'₁₁)` in Theorem `theo:symmetric`
(`eq:krawtchouk_griffiths`, `rotation-su3_v2.tex`, lines 1122–1140) for a symmetric weight
`w.IsSymmetric`. Fixes the three factorial discrepancies in lines 1133–1138:
1. `(ℓ - λ₂₁ - 2λ₃₃)! = (ℓ + a - k₂₁)!` belongs in the numerator rather than the denominator;
2. the factor `[(λ₂₁ - λ₃₃)!]²` cancels and is absent from the numerator;
3. `(-2λ₃₃ - λ₂₁) = a - k₂₁` in the denominator carries a factorial. -/
def symGriffithsF (w : Sl3Weight) (χ θ φ : ℝ) (Λ Λ' : Sl3GTPattern w) (ℓ : ℕ) : ℝ :=
  (-1 : ℝ) ^ Λ.k11 *
    Real.tan φ ^ (ℓ + Λ.k11) *
    Real.tan θ ^ (2 * ℓ + Λ'.k21 - Λ.k21) *
    Real.tan χ ^ (ℓ + Λ'.k21 - Λ.k21 + Λ'.k11) *
    ((Real.cos φ ^ Λ.k21 * Real.cos θ ^ (ℓ + w.a - Λ.k21) * Real.cos χ ^ Λ'.k21) *
      (((ℓ + w.a - Λ.k21).factorial : ℝ) * (Λ'.k21.factorial : ℝ) ^ 2) /
      ((ℓ.factorial : ℝ) * ((ℓ + Λ'.k21 - Λ.k21).factorial : ℝ) *
        ((Λ.k21 - ℓ).factorial : ℝ) * ((Λ.k21 - Λ.k11).factorial : ℝ) *
        (Λ'.k11.factorial : ℝ) * ((w.a - Λ.k21).factorial : ℝ)))

theorem symGriffithsF_def (w : Sl3Weight) (χ θ φ : ℝ) (Λ Λ' : Sl3GTPattern w) (ℓ : ℕ) :
    symGriffithsF w χ θ φ Λ Λ' ℓ =
      (-1 : ℝ) ^ Λ.k11 *
        Real.tan φ ^ (ℓ + Λ.k11) *
        Real.tan θ ^ (2 * ℓ + Λ'.k21 - Λ.k21) *
        Real.tan χ ^ (ℓ + Λ'.k21 - Λ.k21 + Λ'.k11) *
        ((Real.cos φ ^ Λ.k21 * Real.cos θ ^ (ℓ + w.a - Λ.k21) * Real.cos χ ^ Λ'.k21) *
          (((ℓ + w.a - Λ.k21).factorial : ℝ) * (Λ'.k21.factorial : ℝ) ^ 2) /
          ((ℓ.factorial : ℝ) * ((ℓ + Λ'.k21 - Λ.k21).factorial : ℝ) *
            ((Λ.k21 - ℓ).factorial : ℝ) * ((Λ.k21 - Λ.k11).factorial : ℝ) *
            (Λ'.k11.factorial : ℝ) * ((w.a - Λ.k21).factorial : ℝ))) := by rfl

/-- The paper's printed prefactor `f_ℓ` in lines 1122–1140 of `rotation-su3_v2.tex`, kept for the
explicit counterexample `theo_symmetric_paper_counterexample`. -/
def symGriffithsFPaper (w : Sl3Weight) (χ θ φ : ℝ) (Λ Λ' : Sl3GTPattern w) (ℓ : ℕ) : ℝ :=
  (-1 : ℝ) ^ Λ.k11 *
    Real.tan φ ^ (ℓ + Λ.k11) *
    Real.tan θ ^ (2 * ℓ + Λ'.k21 - Λ.k21) *
    Real.tan χ ^ (ℓ + Λ'.k21 - Λ.k21 + Λ'.k11) *
    ((Real.cos φ ^ Λ.k21 * Real.cos θ ^ (ℓ + w.a - Λ.k21) * Real.cos χ ^ Λ'.k21) /
      ((ℓ.factorial : ℝ) * ((ℓ + Λ'.k21 - Λ.k21).factorial : ℝ) *
        ((ℓ + w.a - Λ.k21).factorial : ℝ) * ((Λ.k21 - ℓ).factorial : ℝ))) *
    (((Λ.k21.factorial : ℝ) * (Λ'.k21.factorial : ℝ)) ^ 2 /
      (((Λ.k21 - Λ.k11).factorial : ℝ) * (Λ'.k11.factorial : ℝ) * ((w.a - Λ.k21 : ℕ) : ℝ)))

theorem symGriffithsFPaper_def (w : Sl3Weight) (χ θ φ : ℝ) (Λ Λ' : Sl3GTPattern w) (ℓ : ℕ) :
    symGriffithsFPaper w χ θ φ Λ Λ' ℓ =
      (-1 : ℝ) ^ Λ.k11 *
        Real.tan φ ^ (ℓ + Λ.k11) *
        Real.tan θ ^ (2 * ℓ + Λ'.k21 - Λ.k21) *
        Real.tan χ ^ (ℓ + Λ'.k21 - Λ.k21 + Λ'.k11) *
        ((Real.cos φ ^ Λ.k21 * Real.cos θ ^ (ℓ + w.a - Λ.k21) * Real.cos χ ^ Λ'.k21) /
          ((ℓ.factorial : ℝ) * ((ℓ + Λ'.k21 - Λ.k21).factorial : ℝ) *
            ((ℓ + w.a - Λ.k21).factorial : ℝ) * ((Λ.k21 - ℓ).factorial : ℝ))) *
        (((Λ.k21.factorial : ℝ) * (Λ'.k21.factorial : ℝ)) ^ 2 /
          (((Λ.k21 - Λ.k11).factorial : ℝ) * (Λ'.k11.factorial : ℝ) *
            ((w.a - Λ.k21 : ℕ) : ℝ))) := by rfl

private theorem sigmaMat_sym_expand (w : Sl3Weight) (hw : w.IsSymmetric) (χ θ φ : ℝ)
    (Λ Λ' : Sl3GTPattern w) :
    sigmaMat w χ θ φ Λ Λ' =
      ∑ ℓ ∈ Finset.Icc (Λ.k21 - Λ'.k21) Λ.k21,
        if hℓ : Λ.k21 - Λ'.k21 ≤ ℓ ∧ ℓ ≤ Λ.k21 then
          have hb0 : w.b = 0 := (Sl3Weight.isSymmetric_iff w).mp hw
          let L1 : Sl3GTPattern w := ⟨Λ.k21, 0, ℓ, Λ.hk21, Nat.zero_le _, by omega⟩
          let L2 : Sl3GTPattern w :=
            ⟨w.a + ℓ - Λ.k21, 0, ℓ, by have := Λ.hk21; omega, Nat.zero_le _,
              by have := Λ.hk21; omega⟩
          let L3 : Sl3GTPattern w :=
            ⟨w.a + ℓ - Λ.k21, 0, ℓ + Λ'.k21 - Λ.k21, by have := Λ.hk21; omega, Nat.zero_le _,
              by have := Λ.hk21; have := Λ'.hk21; omega⟩
          let L4 : Sl3GTPattern w :=
            ⟨Λ'.k21, 0, ℓ + Λ'.k21 - Λ.k21, Λ'.hk21, Nat.zero_le _,
              by have := Λ'.hk21; omega⟩
          rhoMat w φ Λ L1 * tauInvMat w L1 L2 * rhoMat w θ L2 L3 *
            tauMat w L3 L4 * rhoMat w χ L4 Λ'
        else 0 := by
  have hb0 : w.b = 0 := (Sl3Weight.isSymmetric_iff w).mp hw
  have hk22 : Λ.k22 = 0 := Nat.eq_zero_of_le_zero (hb0 ▸ Λ.hk22)
  have hk22' : Λ'.k22 = 0 := Nat.eq_zero_of_le_zero (hb0 ▸ Λ'.hk22)
  have hL4 : ∀ L3 : Sl3GTPattern w,
      (∑ L4 : Sl3GTPattern w, tauMat w L3 L4 * rhoMat w χ L4 Λ') =
        if h : L3.k11 ≤ Λ'.k21 ∧ Λ'.k21 + L3.k21 = L3.k11 + w.a then
          let L4 : Sl3GTPattern w := ⟨Λ'.k21, 0, L3.k11, Λ'.hk21, Nat.zero_le _, by omega⟩
          tauMat w L3 L4 * rhoMat w χ L4 Λ'
        else 0 := fun L3 => by
    split_ifs with h
    · let L4 : Sl3GTPattern w := ⟨Λ'.k21, 0, L3.k11, Λ'.hk21, Nat.zero_le _, by omega⟩
      refine Finset.sum_eq_single L4 (fun x _ hx => ?_) (fun hm => absurd (mem_univ _) hm)
      by_cases h1 : x.k21 = Λ'.k21 ∧ x.k22 = Λ'.k22
      · by_cases h2 : L3.k11 = x.k11 ∧ x.k21 + L3.k21 = L3.k11 + w.a
        · exact absurd (Sl3GTPattern.ext (y := L4) h1.1 (by have := x.hk22; dsimp [L4]; omega)
            h2.1.symm) hx
        · rw [tauMat_sym_k w hw L3 x, ite_f h2, zero_mul]
      · rw [rhoMat_def, ite_f h1, mul_zero]
    · refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : x.k21 = Λ'.k21 ∧ x.k22 = Λ'.k22
      · by_cases h2 : L3.k11 = x.k11 ∧ x.k21 + L3.k21 = L3.k11 + w.a
        · have hx11 : x.k11 ≤ x.k21 := by have := x.hk11; have := x.hk22; omega
          exact absurd ⟨by omega, by omega⟩ h
        · rw [tauMat_sym_k w hw L3 x, ite_f h2, zero_mul]
      · rw [rhoMat_def, ite_f h1, mul_zero]
  have hL2 : ∀ L1 : Sl3GTPattern w,
      (∑ L2 : Sl3GTPattern w, tauInvMat w L1 L2 *
        (∑ L3 : Sl3GTPattern w, rhoMat w θ L2 L3 *
          ∑ L4 : Sl3GTPattern w, tauMat w L3 L4 * rhoMat w χ L4 Λ')) =
      if h : L1.k21 - Λ'.k21 ≤ L1.k11 then
        let L2 : Sl3GTPattern w :=
          ⟨w.a + L1.k11 - L1.k21, 0, L1.k11, by have := L1.hk11; have := L1.hk22; omega,
            Nat.zero_le _, by have := L1.hk21; omega⟩
        let L3 : Sl3GTPattern w :=
          ⟨w.a + L1.k11 - L1.k21, 0, L1.k11 + Λ'.k21 - L1.k21,
            by have := L1.hk11; have := L1.hk22; omega, Nat.zero_le _,
            by have := L1.hk21; have := Λ'.hk21; omega⟩
        let L4 : Sl3GTPattern w :=
          ⟨Λ'.k21, 0, L1.k11 + Λ'.k21 - L1.k21, Λ'.hk21, Nat.zero_le _,
            by have := L1.hk11; have := L1.hk22; omega⟩
        tauInvMat w L1 L2 * rhoMat w θ L2 L3 * tauMat w L3 L4 * rhoMat w χ L4 Λ'
      else 0 := fun L1 => by
    have hk22_1 : L1.k22 = 0 := Nat.eq_zero_of_le_zero (hb0 ▸ L1.hk22)
    have hk11_1 : L1.k11 ≤ L1.k21 := by have := L1.hk11; omega
    let L2 : Sl3GTPattern w :=
      ⟨w.a + L1.k11 - L1.k21, 0, L1.k11, by omega, Nat.zero_le _, by have := L1.hk21; omega⟩
    rw [Finset.sum_eq_single L2]
    · simp_rw [hL4]
      split_ifs with h
      · let L3 : Sl3GTPattern w :=
          ⟨w.a + L1.k11 - L1.k21, 0, L1.k11 + Λ'.k21 - L1.k21, by omega, Nat.zero_le _,
            by have := L1.hk21; have := Λ'.hk21; omega⟩
        rw [Finset.sum_eq_single L3]
        · have hc3 : L3.k11 ≤ Λ'.k21 ∧ Λ'.k21 + L3.k21 = L3.k11 + w.a := by
            dsimp [L3]; have := L1.hk21; omega
          rw [dite_t hc3]; dsimp only [L2, L3]; ring
        · intro x _ hx
          by_cases h1 : L2.k21 = x.k21 ∧ L2.k22 = x.k22
          · by_cases h2 : x.k11 ≤ Λ'.k21 ∧ Λ'.k21 + x.k21 = x.k11 + w.a
            · exact absurd (Sl3GTPattern.ext (y := L3)
                (by dsimp [L2, L3] at h1 ⊢; omega)
                (by have := x.hk22; dsimp [L3]; omega)
                (by dsimp [L2, L3] at h1 ⊢; have := L1.hk21; omega)) hx
            · rw [dite_f h2, mul_zero]
          · rw [rhoMat_def, ite_f h1, zero_mul]
        · exact fun hm => absurd (mem_univ _) hm
      · rw [Finset.sum_eq_zero, mul_zero]; intro x _
        by_cases h1 : L2.k21 = x.k21 ∧ L2.k22 = x.k22
        · by_cases h2 : x.k11 ≤ Λ'.k21 ∧ Λ'.k21 + x.k21 = x.k11 + w.a
          · dsimp [L2] at h1; have := L1.hk21; omega
          · rw [dite_f h2, mul_zero]
        · rw [rhoMat_def, ite_f h1, zero_mul]
    · intro x _ hx
      by_cases h1 : L1.k11 = x.k11 ∧ L1.k21 + x.k21 = L1.k11 + w.a
      · exact absurd (Sl3GTPattern.ext (y := L2)
          (by dsimp [L2]; omega) (by have := x.hk22; dsimp [L2]; omega)
          (by dsimp [L2]; omega)) hx
      · rw [tauInvMat_sym w hw L1 x, ite_f h1, zero_mul]
    · exact fun hm => absurd (mem_univ _) hm
  have hreassoc :
      ((rhoMat w φ * tauInvMat w * rhoMat w θ * tauMat w * rhoMat w χ) Λ Λ') =
      ∑ u, rhoMat w φ Λ u *
        ∑ z, tauInvMat w u z *
          ∑ y, rhoMat w θ z y *
            ∑ x, tauMat w y x * rhoMat w χ x Λ' := by
    rw [Matrix.mul_assoc (rhoMat w φ), Matrix.mul_assoc (rhoMat w φ),
      Matrix.mul_assoc (rhoMat w φ), Matrix.mul_assoc (tauInvMat w),
      Matrix.mul_assoc (tauInvMat w), Matrix.mul_assoc (rhoMat w θ)]
    simp only [Matrix.mul_apply]
  rw [sigmaMat_def, hreassoc]
  simp_rw [hL2]
  have hfilt :
      (∑ u : Sl3GTPattern w, rhoMat w φ Λ u *
        (if h : u.k21 - Λ'.k21 ≤ u.k11 then
          let L2 : Sl3GTPattern w :=
            ⟨w.a + u.k11 - u.k21, 0, u.k11, by have := u.hk11; have := u.hk22; omega,
              Nat.zero_le _, by have := u.hk21; omega⟩
          let L3 : Sl3GTPattern w :=
            ⟨w.a + u.k11 - u.k21, 0, u.k11 + Λ'.k21 - u.k21,
              by have := u.hk11; have := u.hk22; omega, Nat.zero_le _,
              by have := u.hk21; have := Λ'.hk21; omega⟩
          let L4 : Sl3GTPattern w :=
            ⟨Λ'.k21, 0, u.k11 + Λ'.k21 - u.k21, Λ'.hk21, Nat.zero_le _,
              by have := u.hk11; have := u.hk22; omega⟩
          tauInvMat w u L2 * rhoMat w θ L2 L3 * tauMat w L3 L4 * rhoMat w χ L4 Λ'
        else 0)) =
      ∑ u ∈ Finset.univ.filter (fun u : Sl3GTPattern w =>
          u.k21 = Λ.k21 ∧ Λ.k21 - Λ'.k21 ≤ u.k11),
        rhoMat w φ Λ u *
          (if h : u.k21 - Λ'.k21 ≤ u.k11 then
            let L2 : Sl3GTPattern w :=
              ⟨w.a + u.k11 - u.k21, 0, u.k11, by have := u.hk11; have := u.hk22; omega,
                Nat.zero_le _, by have := u.hk21; omega⟩
            let L3 : Sl3GTPattern w :=
              ⟨w.a + u.k11 - u.k21, 0, u.k11 + Λ'.k21 - u.k21,
                by have := u.hk11; have := u.hk22; omega, Nat.zero_le _,
                by have := u.hk21; have := Λ'.hk21; omega⟩
            let L4 : Sl3GTPattern w :=
              ⟨Λ'.k21, 0, u.k11 + Λ'.k21 - u.k21, Λ'.hk21, Nat.zero_le _,
                by have := u.hk11; have := u.hk22; omega⟩
            tauInvMat w u L2 * rhoMat w θ L2 L3 * tauMat w L3 L4 * rhoMat w χ L4 Λ'
          else 0) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hnot => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
    by_cases hu : u.k21 = Λ.k21
    · rw [dite_f (by rw [hu]; exact hnot hu), mul_zero]
    · rw [rhoMat_def, ite_f (fun hc => hu hc.1.symm), zero_mul]
  rw [hfilt]
  refine Finset.sum_bij (fun u _ => u.k11)
    (fun u hu => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [Finset.mem_Icc]; have := u.hk11; have := u.hk22; omega)
    (fun a ha b hb heq => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Sl3GTPattern.ext (ha.1.trans hb.1.symm)
        (by have := a.hk22; have := b.hk22; omega) heq)
    (fun ℓ hℓ => by
      simp only [Finset.mem_Icc] at hℓ
      refine ⟨⟨Λ.k21, 0, ℓ, Λ.hk21, Nat.zero_le _, by omega⟩,
        Finset.mem_filter.mpr ⟨mem_univ _, rfl, hℓ.1⟩, rfl⟩)
    (fun u hu => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hℓ : Λ.k21 - Λ'.k21 ≤ u.k11 ∧ u.k11 ≤ Λ.k21 :=
        ⟨hu.2, by have := u.hk11; have := u.hk22; omega⟩
      rw [dite_t (by rw [hu.1]; exact hu.2), dite_t hℓ]
      dsimp only
      have hu_eq : u = ⟨Λ.k21, 0, u.k11, Λ.hk21, Nat.zero_le _, by omega⟩ :=
        Sl3GTPattern.ext hu.1 (by have := u.hk22; dsimp only; omega) rfl
      have hL2_eq : (⟨w.a + u.k11 - u.k21, 0, u.k11, by have := u.hk11; have := u.hk22; omega,
          Nat.zero_le _, by have := u.hk21; omega⟩ : Sl3GTPattern w) =
          ⟨w.a + u.k11 - Λ.k21, 0, u.k11, by have := Λ.hk21; omega, Nat.zero_le _,
            by have := Λ.hk21; omega⟩ := by ext <;> simp [hu.1]
      have hL3_eq : (⟨w.a + u.k11 - u.k21, 0, u.k11 + Λ'.k21 - u.k21,
          by have := u.hk11; have := u.hk22; omega, Nat.zero_le _,
          by have := u.hk21; have := Λ'.hk21; omega⟩ : Sl3GTPattern w) =
          ⟨w.a + u.k11 - Λ.k21, 0, u.k11 + Λ'.k21 - Λ.k21, by have := Λ.hk21; omega, Nat.zero_le _,
            by have := Λ.hk21; have := Λ'.hk21; omega⟩ := by ext <;> simp [hu.1]
      have hL4_eq : (⟨Λ'.k21, 0, u.k11 + Λ'.k21 - u.k21, Λ'.hk21, Nat.zero_le _,
          by have := u.hk11; have := u.hk22; omega⟩ : Sl3GTPattern w) =
          ⟨Λ'.k21, 0, u.k11 + Λ'.k21 - Λ.k21, Λ'.hk21, Nat.zero_le _,
            by have := Λ'.hk21; omega⟩ := by ext <;> simp [hu.1]
      rw [hL2_eq, hL3_eq, hL4_eq]
      let L1u : Sl3GTPattern w := ⟨Λ.k21, 0, u.k11, Λ.hk21, Nat.zero_le _, by omega⟩
      let L2u : Sl3GTPattern w := ⟨w.a + u.k11 - Λ.k21, 0, u.k11, by have := Λ.hk21; omega,
        Nat.zero_le _, by have := Λ.hk21; omega⟩
      have hA : rhoMat w φ Λ u = rhoMat w φ Λ L1u := congrArg (rhoMat w φ Λ) hu_eq
      have hB : tauInvMat w u L2u = tauInvMat w L1u L2u :=
        congrArg (fun x => tauInvMat w x L2u) hu_eq
      rw [hA, hB]
      ring)

/-- Repaired Theorem `theo:symmetric` (`eq:krawtchouk_griffiths`, `rotation-su3_v2.tex`,
lines 1103–1148): for a symmetric `sl₃` representation (`w.IsSymmetric`), `sigmaMat w χ θ φ Λ Λ'`
is given by the bivariate Griffiths–Krawtchouk sum with prefactor `symGriffithsF`. -/
theorem theo_symmetric (w : Sl3Weight) (hw : w.IsSymmetric) (χ θ φ : ℝ)
    (hsχ : Real.sin χ ≠ 0) (hcχ : Real.cos χ ≠ 0)
    (hsθ : Real.sin θ ≠ 0) (hcθ : Real.cos θ ≠ 0)
    (hsφ : Real.sin φ ≠ 0) (hcφ : Real.cos φ ≠ 0)
    (Λ Λ' : Sl3GTPattern w) :
    sigmaMat w χ θ φ Λ Λ' =
      ∑ ℓ ∈ Finset.Icc (Λ.k21 - Λ'.k21) Λ.k21,
        symGriffithsF w χ θ φ Λ Λ' ℓ *
          krawtchouk ℓ Λ.k11 (Real.sin φ ^ 2) Λ.k21 *
          krawtchouk ((ℓ + Λ'.k21 - Λ.k21 : ℕ) : ℤ) ℓ (Real.sin θ ^ 2) (ℓ + w.a - Λ.k21) *
          krawtchouk Λ'.k11 ((ℓ + Λ'.k21 - Λ.k21 : ℕ) : ℤ) (Real.sin χ ^ 2) Λ'.k21 := by
  have hb0 : w.b = 0 := (Sl3Weight.isSymmetric_iff w).mp hw
  have hk22 : Λ.k22 = 0 := Nat.eq_zero_of_le_zero (hb0 ▸ Λ.hk22)
  have hk22' : Λ'.k22 = 0 := Nat.eq_zero_of_le_zero (hb0 ▸ Λ'.hk22)
  rw [sigmaMat_sym_expand w hw χ θ φ Λ Λ']
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  simp only [Finset.mem_Icc] at hℓ
  rw [dite_t hℓ]
  dsimp only
  rw [rhoMat_eq_krawtchouk w φ hsφ hcφ, ite_t ⟨rfl, hk22⟩,
    tauInvMat_sym w hw, ite_t ⟨rfl, by dsimp only; have := Λ.hk21; omega⟩,
    rhoMat_eq_krawtchouk w θ hsθ hcθ, ite_t ⟨rfl, rfl⟩,
    tauMat_sym_k w hw, ite_t ⟨rfl, by dsimp only; have := Λ.hk21; omega⟩,
    rhoMat_eq_krawtchouk w χ hsχ hcχ, ite_t ⟨rfl, hk22'.symm⟩,
    symGriffithsF_def]
  simp only [d21_22_eq, hb0, hk22', Nat.sub_zero, Nat.add_zero]
  have h1 : w.a + ℓ - Λ.k21 = ℓ + w.a - Λ.k21 := by omega
  have h2 : ℓ + w.a - Λ.k21 - ℓ = w.a - Λ.k21 := by have := Λ.hk21; omega
  have h3 : w.a + (ℓ + Λ'.k21 - Λ.k21) - Λ'.k21 = ℓ + w.a - Λ.k21 := by
    have := Λ.hk21; omega
  have h4 : Λ'.k21 - (ℓ + Λ'.k21 - Λ.k21) = Λ.k21 - ℓ := by omega
  have h5 : ℓ + (ℓ + Λ'.k21 - Λ.k21) = 2 * ℓ + Λ'.k21 - Λ.k21 := by omega
  have h6 : Λ.k11 + ℓ = ℓ + Λ.k11 := by omega
  have hsign :
      (-1 : ℝ) ^ Λ.k11 * (-1 : ℝ) ^ (-(Λ.k21 : ℤ)) * (-1 : ℝ) ^ ℓ *
        (-1 : ℝ) ^ (-(Λ'.k21 : ℤ)) * (-1 : ℝ) ^ (ℓ + Λ'.k21 - Λ.k21) =
      (-1 : ℝ) ^ Λ.k11 := by
    have hmul : (-1 : ℝ) ^ (-(Λ.k21 : ℤ)) * (-1 : ℝ) ^ ℓ * (-1 : ℝ) ^ (-(Λ'.k21 : ℤ)) *
        (-1 : ℝ) ^ (ℓ + Λ'.k21 - Λ.k21) = 1 := by
      rw [← zpow_natCast (-1 : ℝ) ℓ, ← zpow_natCast (-1 : ℝ) (ℓ + Λ'.k21 - Λ.k21),
        ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      have hexp : -(Λ.k21 : ℤ) + (ℓ : ℤ) + -(Λ'.k21 : ℤ) + ((ℓ + Λ'.k21 - Λ.k21 : ℕ) : ℤ) =
          2 * ((ℓ : ℤ) - (Λ.k21 : ℤ)) := by omega
      rw [hexp, _root_.zpow_mul]; norm_num
    calc _ = (-1 : ℝ) ^ Λ.k11 * ((-1 : ℝ) ^ (-(Λ.k21 : ℤ)) * (-1 : ℝ) ^ ℓ *
              (-1 : ℝ) ^ (-(Λ'.k21 : ℤ)) * (-1 : ℝ) ^ (ℓ + Λ'.k21 - Λ.k21)) := by ring
      _ = (-1 : ℝ) ^ Λ.k11 := by rw [hmul, mul_one]
  rw [h1, h2, h3, h4, h5, h6]
  have hf1 := fact_ne_zero Λ.k21
  have hf2 := fact_ne_zero (ℓ + w.a - Λ.k21)
  have hf3 := fact_ne_zero ℓ
  have hf4 := fact_ne_zero (ℓ + Λ'.k21 - Λ.k21)
  have hf5 := fact_ne_zero (Λ.k21 - ℓ)
  have hf6 := fact_ne_zero (Λ.k21 - Λ.k11)
  have hf7 := fact_ne_zero Λ'.k11
  have hf8 := fact_ne_zero (w.a - Λ.k21)
  calc _ = ((-1 : ℝ) ^ Λ.k11 * (-1 : ℝ) ^ (-(Λ.k21 : ℤ)) * (-1 : ℝ) ^ ℓ *
              (-1 : ℝ) ^ (-(Λ'.k21 : ℤ)) * (-1 : ℝ) ^ (ℓ + Λ'.k21 - Λ.k21)) *
            (Real.tan φ ^ (ℓ + Λ.k11) * Real.tan θ ^ (2 * ℓ + Λ'.k21 - Λ.k21) *
              Real.tan χ ^ (ℓ + Λ'.k21 - Λ.k21 + Λ'.k11) *
              (Real.cos φ ^ Λ.k21 * Real.cos θ ^ (ℓ + w.a - Λ.k21) * Real.cos χ ^ Λ'.k21) *
              ((Λ.k21.factorial : ℝ) / ((ℓ.factorial : ℝ) * (Λ.k21 - Λ.k11).factorial) *
                (((ℓ + w.a - Λ.k21).factorial : ℝ) / Λ.k21.factorial) *
                (((ℓ + w.a - Λ.k21).factorial : ℝ) /
                  (((ℓ + Λ'.k21 - Λ.k21).factorial : ℝ) * (w.a - Λ.k21).factorial)) *
                ((Λ'.k21.factorial : ℝ) / (ℓ + w.a - Λ.k21).factorial) *
                ((Λ'.k21.factorial : ℝ) / ((Λ'.k11.factorial : ℝ) * (Λ.k21 - ℓ).factorial)))) *
            krawtchouk ℓ Λ.k11 (Real.sin φ ^ 2) Λ.k21 *
            krawtchouk ((ℓ + Λ'.k21 - Λ.k21 : ℕ) : ℤ) ℓ (Real.sin θ ^ 2) (ℓ + w.a - Λ.k21) *
            krawtchouk Λ'.k11 ((ℓ + Λ'.k21 - Λ.k21 : ℕ) : ℤ) (Real.sin χ ^ 2) Λ'.k21 := by ring
    _ = _ := by rw [hsign]; field_simp

/-- Concrete counterexample refuting the printed prefactor `symGriffithsFPaper` in Theorem
`theo:symmetric` (`rotation-su3_v2.tex`, lines 1107–1140): for `w = ⟨2, 0⟩`, `χ = θ = φ = π / 4`,
`Λ = ⟨1, 0, 0⟩`, and `Λ' = ⟨0, 0, 0⟩` (where all denominators are nonzero and only `ℓ = 1`
contributes), the actual entry `sigmaMat` equals `2 * cos(π/4)³` whereas the printed formula gives
`(1/2) * cos(π/4)³`. -/
theorem theo_symmetric_paper_counterexample :
    ¬ (∀ (w : Sl3Weight), w.IsSymmetric →
      ∀ (χ θ φ : ℝ), Real.sin χ ≠ 0 → Real.cos χ ≠ 0 →
        Real.sin θ ≠ 0 → Real.cos θ ≠ 0 → Real.sin φ ≠ 0 → Real.cos φ ≠ 0 →
      ∀ (Λ Λ' : Sl3GTPattern w),
        sigmaMat w χ θ φ Λ Λ' =
          ∑ ℓ ∈ Finset.Icc (Λ.k21 - Λ'.k21) Λ.k21,
            symGriffithsFPaper w χ θ φ Λ Λ' ℓ *
              krawtchouk ℓ Λ.k11 (Real.sin φ ^ 2) Λ.k21 *
              krawtchouk ((ℓ + Λ'.k21 - Λ.k21 : ℕ) : ℤ) ℓ (Real.sin θ ^ 2) (ℓ + w.a - Λ.k21) *
              krawtchouk Λ'.k11 ((ℓ + Λ'.k21 - Λ.k21 : ℕ) : ℤ) (Real.sin χ ^ 2) Λ'.k21) := by
  intro h
  let w : Sl3Weight := ⟨2, 0⟩
  have hw : w.IsSymmetric := (Sl3Weight.isSymmetric_iff w).mpr rfl
  let Λ : Sl3GTPattern w := ⟨1, 0, 0, by decide, by decide, by decide⟩
  let Λ' : Sl3GTPattern w := ⟨0, 0, 0, by decide, by decide, by decide⟩
  have hsin : Real.sin (Real.pi / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hpaper := h w hw (Real.pi / 4) (Real.pi / 4) (Real.pi / 4)
    hsin hcos hsin hcos hsin hcos Λ Λ'
  have hexact := theo_symmetric w hw (Real.pi / 4) (Real.pi / 4) (Real.pi / 4)
    hsin hcos hsin hcos hsin hcos Λ Λ'
  rw [hexact] at hpaper
  have hIcc : Finset.Icc (Λ.k21 - Λ'.k21) Λ.k21 = {1} := by decide
  rw [hIcc, Finset.sum_singleton, Finset.sum_singleton] at hpaper
  have hk1 : krawtchouk 1 0 (Real.sin (Real.pi / 4) ^ 2) 1 = 1 := by
    rw [krawtchouk_def]
    simp [Hypergeometric.terminatingGeneralized_def, Hypergeometric.generalizedCoeff_def,
      Finset.sum_range_succ, ascPochhammer_one]
  have hk2 : krawtchouk 0 1 (Real.sin (Real.pi / 4) ^ 2) 2 = 1 := by
    rw [krawtchouk_def]; simp [Hypergeometric.terminatingGeneralized_zero]
  have hk3 : krawtchouk 0 0 (Real.sin (Real.pi / 4) ^ 2) 0 = 1 := by
    rw [krawtchouk_def]; simp [Hypergeometric.terminatingGeneralized_zero]
  dsimp only [Λ, Λ', w] at hpaper
  norm_num only [Nat.cast_one, Nat.cast_zero] at hpaper
  rw [hk1, hk2, hk3] at hpaper
  simp only [symGriffithsF_def, symGriffithsFPaper_def, Real.tan_pi_div_four] at hpaper
  norm_num [Nat.factorial] at hpaper
  have hsq : (0 : ℝ) < Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) ^ 2 := by positivity
  linarith

/-! ### Subsection 7.2: Bivariate Hybrid Functions in Terms of Krawtchouk and Racah Polynomials -/

/-- Explicit matrix of `S = R^z_η T` (`rotation-su3_v2.tex`, lines 1162–1166). -/
theorem rotZ_mul_rotT_val (η : ℝ) :
    (rotZ η * rotT).1 =
      !![Real.cos η, 0, Real.sin η;
        -Real.sin η, 0, Real.cos η;
        0, -1, 0] := by
  rw [Submonoid.coe_mul, rotZ_val, rotT_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZMat_def, rotTMat_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- Euler-angle specialization `R^z_η T = eulerRot (η + π/2) (π/2) (-π/2)` (lines 1170–1171). -/
theorem rotZ_mul_rotT_eq_eulerRot (η : ℝ) :
    rotZ η * rotT = eulerRot (η + Real.pi / 2) (Real.pi / 2) (-(Real.pi / 2)) := by
  apply Subtype.ext
  rw [rotZ_mul_rotT_val, eulerRot_def, Submonoid.coe_mul, Submonoid.coe_mul,
    rotZ_val, rotY_val, rotZ_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZMat_def, rotYMat_def, Matrix.mul_apply, Fin.sum_univ_three,
      Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]

/-- Change-of-basis matrix `σ = τ ρ_η` for the rotation `S = R^z_η T` (line 1174). -/
def hybridMat (w : Sl3Weight) (η : ℝ) : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ :=
  tauMat w * rhoMat w η

theorem hybridMat_def (w : Sl3Weight) (η : ℝ) :
    hybridMat w η = tauMat w * rhoMat w η := by rfl

/-- `hybridMat w η` is a change-of-basis matrix for `rotZ η * rotT`. -/
theorem hybridMat_isChangeOfBasis (w : Sl3Weight) (η : ℝ) :
    IsChangeOfBasis w (rotZ η * rotT) (hybridMat w η) :=
  isChangeOfBasis_mul (rhoMat_isChangeOfBasis w η) (tauMat_isChangeOfBasis w)

/-- `hybridMat w η` is weighted orthogonal with respect to `gtNormSq`. -/
theorem hybridMat_isWeightedOrthogonal (w : Sl3Weight) (η : ℝ) :
    IsWeightedOrthogonal w (hybridMat w η) :=
  isWeightedOrthogonal_mul (tauMat_isWeightedOrthogonal w) (rhoMat_isWeightedOrthogonal w η)

/-- The exponent `2λ₂₁ + λ'₂₁` in Proposition (lines 1177–1203) is always an exact integer:
`((w.b : ℤ) - w.a + 2 * Λ.k21 + Λ'.k21 : ℝ) = 2 * Λ.l21 + Λ'.l21`. -/
theorem hybridSign_exp_eq (w : Sl3Weight) (Λ' Λ : Sl3GTPattern w) :
    (((w.b : ℤ) - (w.a : ℤ) + 2 * (Λ.k21 : ℤ) + (Λ'.k21 : ℤ) : ℤ) : ℝ) =
      2 * Λ.l21 + Λ'.l21 := by
  simp only [l21_def, l32_def]; push_cast; ring

private theorem interlacing_iff_k {w : Sl3Weight} (Λ' Λ : Sl3GTPattern w) :
    (Λ.l22 ≤ Λ'.l11 ∧ Λ'.l11 ≤ Λ.l21) ↔
      (Λ.k22 ≤ Λ'.k22 + Λ'.k11 ∧ Λ'.k22 + Λ'.k11 ≤ Λ.k21 + w.b) := by
  simp only [l11_def, l21_def, l22_def, l32_def, l33_def]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have : (Λ.k22 : ℝ) ≤ Λ'.k22 + Λ'.k11 := by linarith
      exact_mod_cast this
    · have : (Λ'.k22 : ℝ) + Λ'.k11 ≤ Λ.k21 + w.b := by linarith
      exact_mod_cast this
  · rintro ⟨h1, h2⟩
    have h1r : (Λ.k22 : ℝ) ≤ Λ'.k22 + Λ'.k11 := by exact_mod_cast h1
    have h2r : (Λ'.k22 : ℝ) + Λ'.k11 ≤ Λ.k21 + w.b := by exact_mod_cast h2
    exact ⟨by linarith, by linarith⟩

private theorem sum2_iff_k {w : Sl3Weight} (Λ' Λ : Sl3GTPattern w) :
    (Λ.l21 + Λ.l22 = Λ'.l11 - Λ'.l21 - Λ'.l22) ↔
      Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a := by
  simp only [l11_def, l21_def, l22_def, l32_def, l33_def]
  push_cast
  constructor
  · intro h
    exact Nat.cast_injective (R := ℝ) (by push_cast; linarith)
  · intro h
    have hr : (Λ.k21 : ℝ) + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a := by exact_mod_cast h
    linarith

/-- Vanishing of `hybridMat w η Λ' Λ` whenever `(λ₂₁, λ'₁₁, λ₂₂)` violates the GT interlacing
inequalities `λ₂₂ ≤ λ'₁₁ ≤ λ₂₁`. -/
theorem hybridMat_eq_zero_of_not_interlacing (w : Sl3Weight) (η : ℝ) {Λ' Λ : Sl3GTPattern w}
    (h : ¬ (Λ.l22 ≤ Λ'.l11 ∧ Λ'.l11 ≤ Λ.l21)) : hybridMat w η Λ' Λ = 0 := by
  rw [hybridMat_def, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun M _ => ?_
  by_cases h1 : M.k21 = Λ.k21 ∧ M.k22 = Λ.k22
  · by_cases h2 : Λ'.k22 + Λ'.k11 = M.k22 + M.k11 ∧ M.k21 + M.k22 + Λ'.k21 = Λ'.k11 + w.a
    · exfalso; apply h; rw [interlacing_iff_k]
      have := M.hk11; have := M.hk22; omega
    · rw [tauMat_def, ite_f h2, zero_mul]
  · rw [rhoMat_def, ite_f h1, mul_zero]

/-- Proposition (`rotation-su3_v2.tex`, lines 1177–1203) in explicitly guarded form: exact
Krawtchouk–Racah factorization of `hybridMat w η Λ' Λ`. -/
theorem prop_hybrid_KR (w : Sl3Weight) (η : ℝ)
    (hs : Real.sin η ≠ 0) (hc : Real.cos η ≠ 0) (Λ' Λ : Sl3GTPattern w) :
    hybridMat w η Λ' Λ =
      if Λ.l21 + Λ.l22 = Λ'.l11 - Λ'.l21 - Λ'.l22 ∧ Λ.l22 ≤ Λ'.l11 ∧ Λ'.l11 ≤ Λ.l21 then
        tFactor w Λ'.k21 Λ'.k22 Λ'.k11 *
          (-1 : ℝ) ^ ((w.b : ℤ) - (w.a : ℤ) + 2 * (Λ.k21 : ℤ) + (Λ'.k21 : ℤ)) *
          ((Λ.d21_22.factorial : ℝ) *
            Real.tan η ^ ((Λ'.k22 + Λ'.k11 - Λ.k22) + Λ.k11) *
            Real.cos η ^ Λ.d21_22 /
            ((Λ.k11.factorial : ℝ) *
              ((Λ.k21 + w.b - (Λ'.k22 + Λ'.k11)).factorial : ℝ))) *
          krawtchouk Λ.k11 ((Λ'.k22 + Λ'.k11 : ℤ) - Λ.k22) (Real.sin η ^ 2) Λ.d21_22 *
          racahTilde (Λ.d31_21 : ℤ) (Λ'.d31_21 : ℤ)
            (w.l32 - w.l31 - 1)
            (Λ'.l11 - Λ'.l21 - Λ'.l22 + w.l33 - 1)
            (Λ'.l11 - w.l31 - 1)
            (Λ'.l21 + Λ'.l22 - Λ'.l11 - w.l31 - 1)
      else 0 := by
  by_cases hcond : Λ.l21 + Λ.l22 = Λ'.l11 - Λ'.l21 - Λ'.l22 ∧ Λ.l22 ≤ Λ'.l11 ∧ Λ'.l11 ≤ Λ.l21
  · rw [ite_t hcond]
    have hs2 : Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a := (sum2_iff_k Λ' Λ).mp hcond.1
    have hint : Λ.k22 ≤ Λ'.k22 + Λ'.k11 ∧ Λ'.k22 + Λ'.k11 ≤ Λ.k21 + w.b :=
      (interlacing_iff_k Λ' Λ).mp hcond.2
    let M₀ : Sl3GTPattern w :=
      ⟨Λ.k21, Λ.k22, Λ'.k22 + Λ'.k11 - Λ.k22, Λ.hk21, Λ.hk22, by have := Λ.hk22; omega⟩
    rw [hybridMat_def, Matrix.mul_apply, Finset.sum_eq_single M₀]
    · rw [tauMat_def, ite_t (by dsimp [M₀]; omega),
        rhoMat_eq_krawtchouk w η hs hc M₀ Λ, ite_t ⟨rfl, rfl⟩]
      have hM_l21 : M₀.l21 = Λ.l21 := by simp [M₀, l21_def]
      have hM_l22 : M₀.l22 = Λ.l22 := by simp [M₀, l22_def]
      have hM_l11 : M₀.l11 = Λ'.l11 := by
        simp only [M₀, l11_def, l22_def, Nat.cast_sub hint.1, Nat.cast_add]; ring
      have hM_d31 : M₀.d31_21 = Λ.d31_21 := rfl
      have hsub1 : Λ.d21_22 - M₀.k11 = Λ.k21 + w.b - (Λ'.k22 + Λ'.k11) := by
        rw [d21_22_eq]; dsimp [M₀]; have := Λ.hk22; omega
      have hcast : (M₀.k11 : ℤ) = (Λ'.k22 + Λ'.k11 : ℤ) - Λ.k22 := by dsimp [M₀]; omega
      have hsign :
          (-1 : ℝ) ^ ((Λ'.k22 : ℤ) - (M₀.k21 : ℤ) - (w.b : ℤ)) * (-1 : ℝ) ^ M₀.k11 =
            (-1 : ℝ) ^ ((w.b : ℤ) - (w.a : ℤ) + 2 * (Λ.k21 : ℤ) + (Λ'.k21 : ℤ)) := by
        rw [← zpow_natCast (-1 : ℝ) M₀.k11, ← zpow_add₀ (by norm_num)]
        have hexp :
            ((Λ'.k22 : ℤ) - (M₀.k21 : ℤ) - (w.b : ℤ)) + (M₀.k11 : ℤ) =
              ((w.b : ℤ) - (w.a : ℤ) + 2 * (Λ.k21 : ℤ) + (Λ'.k21 : ℤ)) +
                2 * ((Λ'.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ)) := by
          dsimp [M₀]; omega
        rw [hexp, zpow_add₀ (by norm_num), _root_.zpow_mul]; norm_num
      have hr2 : M₀.l21 + M₀.l22 + w.l33 - 1 = Λ'.l11 - Λ'.l21 - Λ'.l22 + w.l33 - 1 := by
        rw [hM_l21, hM_l22, hcond.1]
      have hr4 : -(M₀.l21 + M₀.l22) - w.l31 - 1 = Λ'.l21 + Λ'.l22 - Λ'.l11 - w.l31 - 1 := by
        rw [hM_l21, hM_l22, hcond.1]; ring
      rw [hM_d31, hM_l11, hr2, hr4, hsub1, hcast]
      calc _ = tFactor w Λ'.k21 Λ'.k22 Λ'.k11 *
                ((-1 : ℝ) ^ ((Λ'.k22 : ℤ) - (M₀.k21 : ℤ) - (w.b : ℤ)) * (-1 : ℝ) ^ M₀.k11) *
                ((Λ.d21_22.factorial : ℝ) * Real.tan η ^ (M₀.k11 + Λ.k11) *
                  Real.cos η ^ Λ.d21_22 /
                  ((Λ.k11.factorial : ℝ) *
                    ((Λ.k21 + w.b - (Λ'.k22 + Λ'.k11)).factorial : ℝ))) *
                krawtchouk Λ.k11 ((Λ'.k22 + Λ'.k11 : ℤ) - Λ.k22) (Real.sin η ^ 2) Λ.d21_22 *
                racahTilde (Λ.d31_21 : ℤ) (Λ'.d31_21 : ℤ) (w.l32 - w.l31 - 1)
                  (Λ'.l11 - Λ'.l21 - Λ'.l22 + w.l33 - 1) (Λ'.l11 - w.l31 - 1)
                  (Λ'.l21 + Λ'.l22 - Λ'.l11 - w.l31 - 1) := by ring
        _ = _ := by rw [hsign]
    · intro M _ hne
      by_cases h1 : M.k21 = Λ.k21 ∧ M.k22 = Λ.k22
      · by_cases h2 : Λ'.k22 + Λ'.k11 = M.k22 + M.k11 ∧ M.k21 + M.k22 + Λ'.k21 = Λ'.k11 + w.a
        · exact absurd (Sl3GTPattern.ext (y := M₀) h1.1 h1.2 (by dsimp [M₀]; omega)) hne
        · rw [tauMat_def, ite_f h2, zero_mul]
      · rw [rhoMat_def, ite_f h1, mul_zero]
    · exact fun hm => absurd (mem_univ _) hm
  · rw [ite_f hcond]
    by_cases hint : Λ.l22 ≤ Λ'.l11 ∧ Λ'.l11 ≤ Λ.l21
    · have hne2 : Λ.k21 + Λ.k22 + Λ'.k21 ≠ Λ'.k11 + w.a := fun hc =>
        hcond ⟨(sum2_iff_k Λ' Λ).mpr hc, hint⟩
      rw [hybridMat_def, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun M _ => ?_
      by_cases h1 : M.k21 = Λ.k21 ∧ M.k22 = Λ.k22
      · rw [tauMat_def, ite_f (fun hc => hne2 (by omega)), zero_mul]
      · rw [rhoMat_def, ite_f h1, mul_zero]
    · exact hybridMat_eq_zero_of_not_interlacing w η hint

/-- Proposition (`rotation-su3_v2.tex`, lines 1177–1203) in the paper's unguarded form: under the
standing line-610 truncation convention `krawtchouk n x p N = 0` outside `0 ≤ x ≤ N`, the formula
of lines 1184–1195 holds identically for all GT patterns `Λ', Λ` without an extra interlacing
guard. -/
theorem prop_hybrid_KR_unguarded (w : Sl3Weight) (η : ℝ)
    (hs : Real.sin η ≠ 0) (hc : Real.cos η ≠ 0) (Λ' Λ : Sl3GTPattern w) :
    hybridMat w η Λ' Λ =
      if Λ.l21 + Λ.l22 = Λ'.l11 - Λ'.l21 - Λ'.l22 then
        tFactor w Λ'.k21 Λ'.k22 Λ'.k11 *
          (-1 : ℝ) ^ ((w.b : ℤ) - (w.a : ℤ) + 2 * (Λ.k21 : ℤ) + (Λ'.k21 : ℤ)) *
          ((Λ.d21_22.factorial : ℝ) *
            Real.tan η ^ (((Λ'.k22 + Λ'.k11 : ℤ) - Λ.k22) + Λ.k11) *
            Real.cos η ^ Λ.d21_22 /
            ((Λ.k11.factorial : ℝ) *
              ((Λ.k21 + w.b - (Λ'.k22 + Λ'.k11)).factorial : ℝ))) *
          krawtchouk Λ.k11 ((Λ'.k22 + Λ'.k11 : ℤ) - Λ.k22) (Real.sin η ^ 2) Λ.d21_22 *
          racahTilde (Λ.d31_21 : ℤ) (Λ'.d31_21 : ℤ)
            (w.l32 - w.l31 - 1)
            (Λ'.l11 - Λ'.l21 - Λ'.l22 + w.l33 - 1)
            (Λ'.l11 - w.l31 - 1)
            (Λ'.l21 + Λ'.l22 - Λ'.l11 - w.l31 - 1)
      else 0 := by
  rw [prop_hybrid_KR w η hs hc Λ' Λ]
  by_cases h1 : Λ.l21 + Λ.l22 = Λ'.l11 - Λ'.l21 - Λ'.l22
  · by_cases h2 : Λ.l22 ≤ Λ'.l11 ∧ Λ'.l11 ≤ Λ.l21
    · rw [ite_t ⟨h1, h2⟩, ite_t h1]
      have hint := (interlacing_iff_k Λ' Λ).mp h2
      have hexp : (((Λ'.k22 + Λ'.k11 : ℤ) - (Λ.k22 : ℤ)) + (Λ.k11 : ℤ)) =
          (((Λ'.k22 + Λ'.k11 - Λ.k22) + Λ.k11 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_natCast]
    · rw [ite_f (fun hc => h2 hc.2), ite_t h1]
      have hk0 : krawtchouk Λ.k11 ((Λ'.k22 + Λ'.k11 : ℤ) - Λ.k22)
          (Real.sin η ^ 2) Λ.d21_22 = 0 := by
        rw [krawtchouk_def]; refine ite_f fun hc => h2 ((interlacing_iff_k Λ' Λ).mpr ?_)
        have := Λ.hk22; rw [d21_22_eq] at hc; omega
      rw [hk0]; ring
  · rw [ite_f (fun hc => h1 hc.1), ite_f h1]

/-- Bivariate hybrid Krawtchouk–Racah function `P_{n₁, n₂}(x₁, x₂)` (`eq:hybrid_KR`,
`rotation-su3_v2.tex`, lines 1207–1213). -/
def hybridKR (n₁ n₂ x₁ x₂ : ℤ) (N : ℕ) (α β δ η : ℝ) : ℝ :=
  krawtchouk n₁ (x₁ - n₂) (Real.sin η ^ 2) (N - 2 * n₂.toNat) *
    racahTilde n₂ x₂ α β ((x₁ : ℝ) - (N : ℝ) - 1) δ

theorem hybridKR_def (n₁ n₂ x₁ x₂ : ℤ) (N : ℕ) (α β δ η : ℝ) :
    hybridKR n₁ n₂ x₁ x₂ N α β δ η =
      krawtchouk n₁ (x₁ - n₂) (Real.sin η ^ 2) (N - 2 * n₂.toNat) *
        racahTilde n₂ x₂ α β ((x₁ : ℝ) - (N : ℝ) - 1) δ := by rfl

/-- Exact identification of the Krawtchouk–Racah factor in `prop_hybrid_KR` with `hybridKR` under
the parameter dictionary of lines 1215–1221 (`N = 2λ₃₁ - λ₂₁ - λ₂₂`, `x₁ = λ'₂₂ + λ'₂₁ + λ₃₁`,
`x₂ = λ₃₁ - λ'₂₁`, `n₁ = λ₁₁ - λ₂₂`, `n₂ = λ₃₁ - λ₂₁`). -/
theorem hybridMat_eq_hybridKR (w : Sl3Weight) (η : ℝ) (Λ' Λ : Sl3GTPattern w)
    (hsec : Λ.l21 + Λ.l22 = Λ'.l11 - Λ'.l21 - Λ'.l22) :
    let N : ℕ := 2 * w.a + w.b - Λ.k21 - Λ.k22
    let x₁ : ℤ := (Λ'.k22 + Λ'.k21 : ℕ)
    let x₂ : ℤ := Λ'.d31_21
    let n₁ : ℤ := Λ.k11
    let n₂ : ℤ := Λ.d31_21
    (N : ℝ) = 2 * w.l31 - Λ.l21 - Λ.l22 ∧
    (x₁ : ℝ) = Λ'.l22 + Λ'.l21 + w.l31 ∧
    (x₂ : ℝ) = w.l31 - Λ'.l21 ∧
    (n₁ : ℝ) = Λ.l11 - Λ.l22 ∧
    (n₂ : ℝ) = w.l31 - Λ.l21 ∧
    krawtchouk Λ.k11 ((Λ'.k22 + Λ'.k11 : ℤ) - Λ.k22) (Real.sin η ^ 2) Λ.d21_22 *
      racahTilde (Λ.d31_21 : ℤ) (Λ'.d31_21 : ℤ)
        (w.l32 - w.l31 - 1)
        (Λ'.l11 - Λ'.l21 - Λ'.l22 + w.l33 - 1)
        (Λ'.l11 - w.l31 - 1)
        (Λ'.l21 + Λ'.l22 - Λ'.l11 - w.l31 - 1) =
      hybridKR n₁ n₂ x₁ x₂ N
        (w.l32 - w.l31 - 1)
        (Λ'.l11 - Λ'.l21 - Λ'.l22 + w.l33 - 1)
        (Λ'.l21 + Λ'.l22 - Λ'.l11 - w.l31 - 1) η := by
  have hs2 := (sum2_iff_k Λ' Λ).mp hsec
  have hk21 := Λ.hk21; have hk22 := Λ.hk22; have hk21' := Λ'.hk21
  have hN_cast : ((2 * w.a + w.b - Λ.k21 - Λ.k22 : ℕ) : ℝ) = 2 * w.l31 - Λ.l21 - Λ.l22 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp only [l31_def, l21_def, l22_def, l32_def, l33_def]; push_cast; ring
  have hx1_cast : ((Λ'.k22 + Λ'.k21 : ℕ) : ℝ) = Λ'.l22 + Λ'.l21 + w.l31 := by
    simp only [l31_def, l21_def, l22_def, l32_def, l33_def]; push_cast; ring
  have hx2_cast : (Λ'.d31_21 : ℝ) = w.l31 - Λ'.l21 := by
    rw [d31_21_eq, Nat.cast_sub hk21']; simp only [l31_def, l21_def, l32_def]; push_cast; ring
  have hn1_cast : (Λ.k11 : ℝ) = Λ.l11 - Λ.l22 := by simp [l11_def]
  have hn2_cast : (Λ.d31_21 : ℝ) = w.l31 - Λ.l21 := by
    rw [d31_21_eq, Nat.cast_sub hk21]; simp only [l31_def, l21_def, l32_def]; push_cast; ring
  refine ⟨hN_cast, hx1_cast, hx2_cast, hn1_cast, hn2_cast, ?_⟩
  rw [hybridKR_def]
  have hx_eq : ((Λ'.k22 + Λ'.k21 : ℕ) : ℤ) - (Λ.d31_21 : ℤ) =
      (Λ'.k22 + Λ'.k11 : ℤ) - (Λ.k22 : ℤ) := by rw [d31_21_eq]; omega
  have hN2 : 2 * w.a + w.b - Λ.k21 - Λ.k22 - 2 * (Λ.d31_21 : ℤ).toNat = Λ.d21_22 := by
    rw [Int.toNat_natCast, d31_21_eq, d21_22_eq]; omega
  have hgam : (((Λ'.k22 + Λ'.k21 : ℕ) : ℤ) : ℝ) -
      ((2 * w.a + w.b - Λ.k21 - Λ.k22 : ℕ) : ℝ) - 1 = Λ'.l11 - w.l31 - 1 := by
    rw [Int.cast_natCast, hx1_cast, hN_cast]; linarith
  rw [hx_eq, hN2, hgam]

/-! ### Recurrence and Difference Support Relations for `hybridMat` (Lines 1223–1228) -/

private theorem psiGtMat_hybrid_00 (w : Sl3Weight) (η : ℝ) :
    psiGtMat w (rotZ η * rotT) 0 0 =
      (Real.cos η ^ 2) • gtMat w 0 0 -
      (Real.cos η * Real.sin η) • (gtMat w 0 1 + gtMat w 1 0) +
      (Real.sin η ^ 2) • gtMat w 1 1 := by
  ext M Λ
  rw [psiGtMat_def, rotZ_mul_rotT_val]
  simp [Fin.sum_univ_three]
  ring

private theorem psiGtMat_hybrid_10 (w : Sl3Weight) (η : ℝ) :
    psiGtMat w (rotZ η * rotT) 1 0 =
      (-Real.cos η) • gtMat w 2 0 + (Real.sin η) • gtMat w 2 1 := by
  ext M Λ
  rw [psiGtMat_def, rotZ_mul_rotT_val]
  simp [Fin.sum_univ_three]

private theorem psiGtMat_hybrid_01 (w : Sl3Weight) (η : ℝ) :
    psiGtMat w (rotZ η * rotT) 0 1 =
      (-Real.cos η) • gtMat w 0 2 + (Real.sin η) • gtMat w 1 2 := by
  ext M Λ
  rw [psiGtMat_def, rotZ_mul_rotT_val]
  simp [Fin.sum_univ_three]
  ring

private theorem psiGtMat_hybridInv_00 (w : Sl3Weight) (η : ℝ) :
    psiGtMat w (rotZ η * rotT)⁻¹ 0 0 =
      (Real.cos η ^ 2) • gtMat w 0 0 +
      (Real.cos η * Real.sin η) • (gtMat w 0 2 + gtMat w 2 0) +
      (Real.sin η ^ 2) • gtMat w 2 2 := by
  have hinv : ((rotZ η * rotT)⁻¹).1 = (rotZ η * rotT).1ᵀ := by
    have hmem := (Matrix.mem_specialOrthogonalGroup_iff.mp (rotZ η * rotT).2).1
    have h1 : ((rotZ η * rotT)⁻¹).1 * (rotZ η * rotT).1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel (rotZ η * rotT))
    calc ((rotZ η * rotT)⁻¹).1
        = ((rotZ η * rotT)⁻¹).1 * ((rotZ η * rotT).1 * (rotZ η * rotT).1ᵀ) := by
          rw [(Matrix.mem_orthogonalGroup_iff _ _).mp hmem, Matrix.mul_one]
      _ = (((rotZ η * rotT)⁻¹).1 * (rotZ η * rotT).1) * (rotZ η * rotT).1ᵀ := by
          rw [Matrix.mul_assoc]
      _ = (rotZ η * rotT).1ᵀ := by rw [h1, Matrix.one_mul]
  ext M Λ
  rw [psiGtMat_def, hinv, rotZ_mul_rotT_val]
  simp [Fin.sum_univ_three]
  ring

/-- Recurrence relation and shift support for `hybridMat` with `g = e₁₁` (line 1224):
`hybridMat w η * Ψ_S(e₁₁) = e₁₁ * hybridMat w η`, with diagonal eigenvalue `λ'₁₁` and column
shifts `(n₁ + ε, n₂)` (`ε ∈ {-1, 0, 1}`) preserving `N = 2λ₃₁ - λ₂₁ - λ₂₂`. -/
theorem hybridMat_recurrence_e11 (w : Sl3Weight) (η : ℝ) (Λ' Λ : Sl3GTPattern w) :
    (hybridMat w η * psiGtMat w (rotZ η * rotT) 0 0) Λ' Λ = Λ'.l11 * hybridMat w η Λ' Λ ∧
    (∀ M : Sl3GTPattern w, psiGtMat w (rotZ η * rotT) 0 0 M Λ ≠ 0 →
      M.k21 + M.k22 = Λ.k21 + Λ.k22 ∧ M.d31_21 = Λ.d31_21 ∧
      ∃ ε : ℤ, ε ∈ ({-1, 0, 1} : Finset ℤ) ∧ (M.k11 : ℤ) = (Λ.k11 : ℤ) + ε) := by
  constructor
  · have h := congrFun (congrFun
      ((isChangeOfBasis_iff _ _ _).mp (hybridMat_isChangeOfBasis w η) 0 0) Λ') Λ
    rw [h, Matrix.mul_apply, Finset.sum_eq_single Λ']
    · simp [gtMat_def]
    · intro x _ hx; simp [gtMat_def, Ne.symm hx]
    · exact fun hm => absurd (mem_univ _) hm
  · intro M hne
    rw [psiGtMat_hybrid_00] at hne
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gtMat_def] at hne
    by_cases h0 : M = Λ
    · subst h0; exact ⟨rfl, rfl, 0, by decide, by omega⟩
    · by_cases h1 : M.k21 = Λ.k21 ∧ M.k22 = Λ.k22 ∧ M.k11 = Λ.k11 + 1
      · exact ⟨by omega, by simp [d31_21_eq, h1.1], 1, by decide, by omega⟩
      · by_cases h2 : M.k21 = Λ.k21 ∧ M.k22 = Λ.k22 ∧ M.k11 + 1 = Λ.k11
        · exact ⟨by omega, by simp [d31_21_eq, h2.1], -1, by decide, by omega⟩
        · simp only [ite_f h0, ite_f h1, ite_f h2] at hne
          exact absurd (by ring) hne

/-- Recurrence relation and shift support for `hybridMat` with `g = e₂₁ e₁₂` (lines 1224–1225):
`hybridMat w η * Ψ_S(e₂₁ e₁₂) = (e₂₁ e₁₂) * hybridMat w η`, with diagonal eigenvalue
`(λ'₂₁ - λ'₁₁)(λ'₁₁ - λ'₂₂ + 1)` and column shifts among `(n₁ + ε, n₂)`, `(n₁, n₂ + ε)`,
`(n₁ + ε, n₂ - ε)`, `(n₁ + 2ε, n₂ - ε)` (`ε ∈ {-1, 0, 1}`) preserving `N`. -/
theorem hybridMat_recurrence_e21_e12 (w : Sl3Weight) (η : ℝ) (Λ' Λ : Sl3GTPattern w) :
    (hybridMat w η * (psiGtMat w (rotZ η * rotT) 1 0 * psiGtMat w (rotZ η * rotT) 0 1)) Λ' Λ =
      (Λ'.l21 - Λ'.l11) * (Λ'.l11 - Λ'.l22 + 1) * hybridMat w η Λ' Λ ∧
    (∀ M : Sl3GTPattern w,
      (psiGtMat w (rotZ η * rotT) 1 0 * psiGtMat w (rotZ η * rotT) 0 1) M Λ ≠ 0 →
      M.k21 + M.k22 = Λ.k21 + Λ.k22 ∧
      ∃ ε : ℤ, ε ∈ ({-1, 0, 1} : Finset ℤ) ∧
        (((M.k11 : ℤ) = (Λ.k11 : ℤ) + ε ∧ (M.d31_21 : ℤ) = (Λ.d31_21 : ℤ)) ∨
         ((M.k11 : ℤ) = (Λ.k11 : ℤ) ∧ (M.d31_21 : ℤ) = (Λ.d31_21 : ℤ) + ε) ∨
         ((M.k11 : ℤ) = (Λ.k11 : ℤ) + ε ∧ (M.d31_21 : ℤ) = (Λ.d31_21 : ℤ) - ε) ∨
         ((M.k11 : ℤ) = (Λ.k11 : ℤ) + 2 * ε ∧ (M.d31_21 : ℤ) = (Λ.d31_21 : ℤ) - ε))) := by
  constructor
  · have h10 := (isChangeOfBasis_iff _ _ _).mp (hybridMat_isChangeOfBasis w η) 1 0
    have h01 := (isChangeOfBasis_iff _ _ _).mp (hybridMat_isChangeOfBasis w η) 0 1
    have hcomb :
        hybridMat w η * (psiGtMat w (rotZ η * rotT) 1 0 * psiGtMat w (rotZ η * rotT) 0 1) =
          (gtMat w 1 0 * gtMat w 0 1) * hybridMat w η := by
      rw [← Matrix.mul_assoc, h10, Matrix.mul_assoc, h01, Matrix.mul_assoc]
    have hdiag : gtMat w 1 0 * gtMat w 0 1 =
        Matrix.diagonal fun P => (P.l21 - P.l11) * (P.l11 - P.l22 + 1) := by
      ext P Q
      rw [Matrix.mul_apply, Matrix.diagonal_apply]
      by_cases hPQ : P = Q
      · subst hPQ; rw [ite_t rfl]
        by_cases hlt : P.k11 + 1 ≤ P.d21_22
        · let R : Sl3GTPattern w := ⟨P.k21, P.k22, P.k11 + 1, P.hk21, P.hk22, hlt⟩
          rw [Finset.sum_eq_single R]
          · simp [gtMat_def, R]
          · intro x _ hx
            by_cases h1 : P.k21 = x.k21 ∧ P.k22 = x.k22 ∧ P.k11 + 1 = x.k11
            · exact absurd (Sl3GTPattern.ext (y := R) h1.1.symm h1.2.1.symm h1.2.2.symm) hx
            · simp only [gtMat_def]; rw [ite_f h1, zero_mul]
          · exact fun hm => absurd (mem_univ _) hm
        · have hzero : P.l21 - P.l11 = 0 := by
            have hle := P.hk11; have hk22 := P.hk22
            have heq : P.k11 = P.k21 + (w.b - P.k22) := by
              rw [d21_22_eq] at hlt; omega
            simp only [l11_def, l21_def, l22_def, l32_def, l33_def, heq, Nat.cast_add,
              Nat.cast_sub hk22]; push_cast; ring
          rw [hzero, zero_mul]
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases h1 : P.k21 = x.k21 ∧ P.k22 = x.k22 ∧ P.k11 + 1 = x.k11
          · exfalso; have := x.hk11; rw [d21_22_eq] at hlt; omega
          · simp only [gtMat_def]; rw [ite_f h1, zero_mul]
      · rw [ite_f hPQ]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases h1 : P.k21 = x.k21 ∧ P.k22 = x.k22 ∧ P.k11 + 1 = x.k11
        · by_cases h2 : x.k21 = Q.k21 ∧ x.k22 = Q.k22 ∧ x.k11 = Q.k11 + 1
          · exact absurd (Sl3GTPattern.ext (h1.1.trans h2.1) (h1.2.1.trans h2.2.1) (by omega)) hPQ
          · simp only [gtMat_def]; rw [ite_f h2, mul_zero]
        · simp only [gtMat_def]; rw [ite_f h1, zero_mul]
    rw [hcomb, hdiag, Matrix.diagonal_mul]
  · intro M hne
    rw [psiGtMat_hybrid_10, psiGtMat_hybrid_01, Matrix.mul_apply] at hne
    obtain ⟨R, _, hR⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hL : ((-Real.cos η) • gtMat w 2 0 + Real.sin η • gtMat w 2 1) M R ≠ 0 :=
      left_ne_zero_of_mul hR
    have hR' : ((-Real.cos η) • gtMat w 0 2 + Real.sin η • gtMat w 1 2) R Λ ≠ 0 :=
      right_ne_zero_of_mul hR
    have hstep1 :
        (R.k21 = Λ.k21 + 1 ∧ R.k22 = Λ.k22 ∧ R.k11 = Λ.k11 + 1) ∨
        (R.k21 = Λ.k21 ∧ R.k22 = Λ.k22 + 1 ∧ R.k11 = Λ.k11) ∨
        (R.k21 = Λ.k21 + 1 ∧ R.k22 = Λ.k22 ∧ R.k11 = Λ.k11) ∨
        (R.k21 = Λ.k21 ∧ R.k22 = Λ.k22 + 1 ∧ R.k11 + 1 = Λ.k11) := by
      by_contra hnot
      push Not at hnot
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, gtMat_def] at hR'
      have ha : ¬(R.k21 = Λ.k21 + 1 ∧ R.k22 = Λ.k22 ∧ R.k11 = Λ.k11 + 1) := fun h =>
        hnot.1 h.1 h.2.1 h.2.2
      have hb : ¬(R.k21 = Λ.k21 ∧ R.k22 = Λ.k22 + 1 ∧ R.k11 = Λ.k11) := fun h =>
        hnot.2.1 h.1 h.2.1 h.2.2
      have hc : ¬(R.k21 = Λ.k21 + 1 ∧ R.k22 = Λ.k22 ∧ R.k11 = Λ.k11) := fun h =>
        hnot.2.2.1 h.1 h.2.1 h.2.2
      have hd : ¬(R.k21 = Λ.k21 ∧ R.k22 = Λ.k22 + 1 ∧ R.k11 + 1 = Λ.k11) := fun h =>
        hnot.2.2.2 h.1 h.2.1 h.2.2
      simp only [ite_f ha, ite_f hb, ite_f hc, ite_f hd] at hR'
      exact hR' (by ring)
    have hstep2 :
        (M.k21 + 1 = R.k21 ∧ M.k22 = R.k22 ∧ M.k11 + 1 = R.k11) ∨
        (M.k21 = R.k21 ∧ M.k22 + 1 = R.k22 ∧ M.k11 = R.k11) ∨
        (M.k21 + 1 = R.k21 ∧ M.k22 = R.k22 ∧ M.k11 = R.k11) ∨
        (M.k21 = R.k21 ∧ M.k22 + 1 = R.k22 ∧ M.k11 = R.k11 + 1) := by
      by_contra hnot
      push Not at hnot
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, gtMat_def] at hL
      have ha : ¬(M.k21 + 1 = R.k21 ∧ M.k22 = R.k22 ∧ M.k11 + 1 = R.k11) := fun h =>
        hnot.1 h.1 h.2.1 h.2.2
      have hb : ¬(M.k21 = R.k21 ∧ M.k22 + 1 = R.k22 ∧ M.k11 = R.k11) := fun h =>
        hnot.2.1 h.1 h.2.1 h.2.2
      have hc : ¬(M.k21 + 1 = R.k21 ∧ M.k22 = R.k22 ∧ M.k11 = R.k11) := fun h =>
        hnot.2.2.1 h.1 h.2.1 h.2.2
      have hd : ¬(M.k21 = R.k21 ∧ M.k22 + 1 = R.k22 ∧ M.k11 = R.k11 + 1) := fun h =>
        hnot.2.2.2 h.1 h.2.1 h.2.2
      simp only [ite_f ha, ite_f hb, ite_f hc, ite_f hd] at hL
      exact hL (by ring)
    have hM := M.hk21; have hΛ := Λ.hk21
    rcases hstep1 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
      rcases hstep2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
    all_goals refine ⟨by omega, ?_⟩
    · exact ⟨0, by decide, Or.inl ⟨by omega, by simp [d31_21_eq]; omega⟩⟩
    · exact ⟨1, by decide, Or.inr (Or.inr (Or.inl ⟨by omega, by simp [d31_21_eq]; omega⟩))⟩
    · exact ⟨1, by decide, Or.inl ⟨by omega, by simp [d31_21_eq]; omega⟩⟩
    · exact ⟨1, by decide, Or.inr (Or.inr (Or.inr ⟨by omega, by simp [d31_21_eq]; omega⟩))⟩
    · exact ⟨-1, by decide, Or.inr (Or.inr (Or.inl ⟨by omega, by simp [d31_21_eq]; omega⟩))⟩
    · exact ⟨0, by decide, Or.inl ⟨by omega, by simp [d31_21_eq]; omega⟩⟩
    · exact ⟨1, by decide, Or.inr (Or.inl ⟨by omega, by simp [d31_21_eq]; omega⟩)⟩
    · exact ⟨1, by decide, Or.inl ⟨by omega, by simp [d31_21_eq]; omega⟩⟩
    · exact ⟨-1, by decide, Or.inl ⟨by omega, by simp [d31_21_eq]; omega⟩⟩
    · exact ⟨-1, by decide, Or.inr (Or.inl ⟨by omega, by simp [d31_21_eq]; omega⟩)⟩
    · exact ⟨0, by decide, Or.inl ⟨by omega, by simp [d31_21_eq]; omega⟩⟩
    · exact ⟨1, by decide, Or.inr (Or.inr (Or.inl ⟨by omega, by simp [d31_21_eq]; omega⟩))⟩
    · exact ⟨-1, by decide, Or.inr (Or.inr (Or.inr ⟨by omega, by simp [d31_21_eq]; omega⟩))⟩
    · exact ⟨-1, by decide, Or.inl ⟨by omega, by simp [d31_21_eq]; omega⟩⟩
    · exact ⟨-1, by decide, Or.inr (Or.inr (Or.inl ⟨by omega, by simp [d31_21_eq]; omega⟩))⟩
    · exact ⟨0, by decide, Or.inl ⟨by omega, by simp [d31_21_eq]; omega⟩⟩

/-- Difference relation and shift support for `hybridMat` with `g = e₁₁` (lines 1226–1227):
`hybridMat w η * e₁₁ = Ψ_{S⁻¹}(e₁₁) * hybridMat w η`, with diagonal eigenvalue `λ₁₁` and row
shifts `(x₁ + ε, x₂)` and `(x₁ + ε, x₂ - ε)` (`ε ∈ {-1, 0, 1}`) preserving the sector invariant
`k'₁₁ - k'₂₁`. -/
theorem hybridMat_difference_e11 (w : Sl3Weight) (η : ℝ) (Λ' Λ : Sl3GTPattern w) :
    Λ.l11 * hybridMat w η Λ' Λ =
      (psiGtMat w (rotZ η * rotT)⁻¹ 0 0 * hybridMat w η) Λ' Λ ∧
    (∀ M' : Sl3GTPattern w, psiGtMat w (rotZ η * rotT)⁻¹ 0 0 Λ' M' ≠ 0 →
      (M'.k11 : ℤ) - (M'.k21 : ℤ) = (Λ'.k11 : ℤ) - (Λ'.k21 : ℤ) ∧
      ∃ ε : ℤ, ε ∈ ({-1, 0, 1} : Finset ℤ) ∧
        (((M'.k22 + M'.k21 : ℕ) : ℤ) = ((Λ'.k22 + Λ'.k21 : ℕ) : ℤ) + ε ∧
          ((M'.d31_21 : ℤ) = (Λ'.d31_21 : ℤ) ∨ (M'.d31_21 : ℤ) = (Λ'.d31_21 : ℤ) - ε))) := by
  constructor
  · have hcb := isChangeOfBasis_gtUsl3Rep (hybridMat_isChangeOfBasis w η)
      (psiR (rotZ η * rotT)⁻¹ (uE ℝ 0 0))
    rw [← AlgHom.comp_apply (psiR (rotZ η * rotT)), ← psiR_mul, mul_inv_cancel,
      gtUsl3Rep_psiR_uE, psiGtMat_one, gtUsl3Rep_psiR_uE] at hcb
    have hent := congrFun (congrFun hcb Λ') Λ
    rw [← hent, Matrix.mul_apply, Finset.sum_eq_single Λ]
    · simp [gtMat_def]; ring
    · intro x _ hx; simp [gtMat_def, hx]
    · exact fun hm => absurd (mem_univ _) hm
  · intro M' hne
    rw [psiGtMat_hybridInv_00] at hne
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, gtMat_def] at hne
    have hM := M'.hk21; have hL := Λ'.hk21
    by_cases h0 : Λ' = M'
    · subst h0; exact ⟨rfl, 0, by decide, by omega, Or.inl rfl⟩
    · by_cases h1 : Λ'.k21 = M'.k21 + 1 ∧ Λ'.k22 = M'.k22 ∧ Λ'.k11 = M'.k11 + 1
      · exact ⟨by omega, -1, by decide, by omega, Or.inr (by simp [d31_21_eq]; omega)⟩
      · by_cases h2 : Λ'.k21 = M'.k21 ∧ Λ'.k22 = M'.k22 + 1 ∧ Λ'.k11 = M'.k11
        · exact ⟨by omega, -1, by decide, by omega, Or.inl (by simp [d31_21_eq]; omega)⟩
        · by_cases h3 : Λ'.k21 + 1 = M'.k21 ∧ Λ'.k22 = M'.k22 ∧ Λ'.k11 + 1 = M'.k11
          · exact ⟨by omega, 1, by decide, by omega, Or.inr (by simp [d31_21_eq]; omega)⟩
          · by_cases h4 : Λ'.k21 = M'.k21 ∧ Λ'.k22 + 1 = M'.k22 ∧ Λ'.k11 = M'.k11
            · exact ⟨by omega, 1, by decide, by omega, Or.inl (by simp [d31_21_eq]; omega)⟩
            · simp only [ite_f h0, ite_f h1, ite_f h2, ite_f h3, ite_f h4] at hne
              exact absurd (by ring) hne

/-- Difference relation and shift support for `hybridMat` with `g = J` (line 1228):
`hybridMat w η * J = J̄ * hybridMat w η`, with diagonal eigenvalue `(1/4)(λ₂₁ - λ₂₂)(λ₂₁ - λ₂₂ + 2)`
and row shifts `(x₁, x₂ + ε)` (`ε ∈ {-1, 0, 1}`) preserving both `x₁` and the sector invariant. -/
theorem hybridMat_difference_J (w : Sl3Weight) (η : ℝ) (Λ' Λ : Sl3GTPattern w) :
    (1 / 4 : ℝ) * (Λ.l21 - Λ.l22) * (Λ.l21 - Λ.l22 + 2) * hybridMat w η Λ' Λ =
      (gtUsl3Rep w (uJbar ℝ) * hybridMat w η) Λ' Λ ∧
    (∀ M' : Sl3GTPattern w, gtUsl3Rep w (uJbar ℝ) Λ' M' ≠ 0 →
      (M'.k11 : ℤ) - (M'.k21 : ℤ) = (Λ'.k11 : ℤ) - (Λ'.k21 : ℤ) ∧
      M'.k22 + M'.k21 = Λ'.k22 + Λ'.k21 ∧
      ∃ ε : ℤ, ε ∈ ({-1, 0, 1} : Finset ℤ) ∧ (M'.d31_21 : ℤ) = (Λ'.d31_21 : ℤ) + ε) := by
  have hrhoJ : rhoMat w η * gtUsl3Rep w (uJ ℝ) = gtUsl3Rep w (uJ ℝ) * rhoMat w η := by
    rw [gtUsl3Rep_uJ]; ext P Q
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : P.k21 = Q.k21 ∧ P.k22 = Q.k22
    · have hl : P.l21 - P.l22 = Q.l21 - Q.l22 := by simp [l21_def, l22_def, h.1, h.2]
      rw [hl]; ring
    · rw [rhoMat_def, ite_f h]; ring
  have hpsiT_Jbar : gtUsl3Rep w (psiR rotT (uJbar ℝ)) = gtUsl3Rep w (uJ ℝ) := by
    rw [uJbar_def, uJ_def, uH_def]
    simp only [map_add, map_smul, map_pow, map_sub, map_mul, gtUsl3Rep_psiR_uE, gtUsl3Rep_uE,
      psiGtMat_rotT_00, psiGtMat_rotT_22, psiGtMat_rotT_20, psiGtMat_rotT_02]
  have htauJ : tauMat w * gtUsl3Rep w (uJ ℝ) = gtUsl3Rep w (uJbar ℝ) * tauMat w := by
    have h := isChangeOfBasis_gtUsl3Rep (tauMat_isChangeOfBasis w) (uJbar ℝ)
    rwa [hpsiT_Jbar] at h
  constructor
  · have hhyb : hybridMat w η * gtUsl3Rep w (uJ ℝ) =
        gtUsl3Rep w (uJbar ℝ) * hybridMat w η := by
      rw [hybridMat_def, Matrix.mul_assoc, hrhoJ, ← Matrix.mul_assoc, htauJ, Matrix.mul_assoc]
    have hent := congrFun (congrFun hhyb Λ') Λ
    rw [← hent, gtUsl3Rep_uJ, Matrix.mul_diagonal]; ring
  · intro M' hne
    by_cases hEq : Λ' = M'
    · subst hEq; exact ⟨rfl, rfl, 0, by decide, by omega⟩
    · have hD : gtMat w 0 0 - gtMat w 2 2 = Matrix.diagonal fun X => X.l11 + X.l21 + X.l22 := by
        ext X Y; by_cases h : X = Y <;> simp [Matrix.sub_apply, gtMat_def, h]; ring
      rw [uJbar_def] at hne
      simp only [map_add, map_smul, map_sub, map_mul, gtUsl3Rep_uE, hD, sq,
        Matrix.diagonal_mul_diagonal, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply, ite_f hEq, mul_zero, add_zero, zero_add] at hne
      rw [Matrix.mul_apply] at hne
      obtain ⟨R, _, hR⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have h20 : gtMat w 2 0 Λ' R ≠ 0 := left_ne_zero_of_mul hR
      have h02 : gtMat w 0 2 R M' ≠ 0 := right_ne_zero_of_mul hR
      have hs1 :
          (R.k21 = M'.k21 + 1 ∧ R.k22 = M'.k22 ∧ R.k11 = M'.k11 + 1) ∨
          (R.k21 = M'.k21 ∧ R.k22 = M'.k22 + 1 ∧ R.k11 = M'.k11) := by
        simp only [gtMat_def] at h02; split_ifs at h02 <;>
          first | exact absurd rfl h02 | exact Or.inl (by assumption) | exact Or.inr (by assumption)
      have hs2 :
          (Λ'.k21 + 1 = R.k21 ∧ Λ'.k22 = R.k22 ∧ Λ'.k11 + 1 = R.k11) ∨
          (Λ'.k21 = R.k21 ∧ Λ'.k22 + 1 = R.k22 ∧ Λ'.k11 = R.k11) := by
        simp only [gtMat_def] at h20; split_ifs at h20 <;>
          first | exact absurd rfl h20 | exact Or.inl (by assumption) | exact Or.inr (by assumption)
      have hM := M'.hk21; have hL := Λ'.hk21
      rcases hs1 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hs2 with ⟨_, _, _⟩ | ⟨_, _, _⟩
      · exact ⟨by omega, by omega, 0, by decide, by simp [d31_21_eq]; omega⟩
      · exact ⟨by omega, by omega, 1, by decide, by simp [d31_21_eq]; omega⟩
      · exact ⟨by omega, by omega, -1, by decide, by simp [d31_21_eq]; omega⟩
      · exact ⟨by omega, by omega, 0, by decide, by simp [d31_21_eq]; omega⟩

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Unconditional non-degenerate witness for the general `sl₃` representation `w = ⟨2, 1⟩`
(15-dimensional, neither symmetric nor dual-symmetric), nontrivial angles `(π/4, π/3, π/6)`, and
distinct GT patterns `Λ' ≠ Λ` satisfying all hypotheses of `prop_rho`, `prop_tau`, and
`prop_hybrid_KR` with strictly nonzero matrix entries. -/
theorem nonvacuity_witness_general :
    ∃ (w : Sl3Weight) (χ θ φ : ℝ) (Λ' Λ : Sl3GTPattern w),
      w.a = 2 ∧ w.b = 1 ∧ ¬w.IsSymmetric ∧ ¬w.IsDualSymmetric ∧
      Fintype.card (Sl3GTPattern w) = 15 ∧
      Real.sin χ ≠ 0 ∧ Real.cos χ ≠ 0 ∧
      Real.sin θ ≠ 0 ∧ Real.cos θ ≠ 0 ∧
      Real.sin φ ≠ 0 ∧ Real.cos φ ≠ 0 ∧
      Λ' ≠ Λ ∧
      Λ.l22 ≤ Λ'.l11 ∧ Λ'.l11 ≤ Λ.l21 ∧
      Λ.l21 + Λ.l22 = Λ'.l11 - Λ'.l21 - Λ'.l22 ∧
      tauMat w Λ' Λ ≠ 0 ∧ rhoMat w φ Λ Λ ≠ 0 ∧ hybridMat w χ Λ' Λ ≠ 0 := by
  let w : Sl3Weight := ⟨2, 1⟩
  let Λ : Sl3GTPattern w := Sl3GTPattern.highest w
  let Λ' : Sl3GTPattern w := Sl3GTPattern.highestT w
  have hwa : w.a = 2 := rfl
  have hwb : w.b = 1 := rfl
  have hcard : Fintype.card (Sl3GTPattern w) = 15 := by
    let e : Sl3GTPattern w ≃
        { p : Fin 3 × Fin 2 × Fin 4 // p.2.2.1 ≤ p.1.1 + (1 - p.2.1.1) } :=
      { toFun := fun P =>
          ⟨(⟨P.k21, Nat.lt_succ_of_le P.hk21⟩,
            ⟨P.k22, Nat.lt_succ_of_le P.hk22⟩,
            ⟨P.k11, Nat.lt_succ_of_le (by have := P.hk21; have := P.hk11; omega)⟩), P.hk11⟩
        invFun := fun ⟨⟨i, j, k⟩, hk⟩ =>
          ⟨i.1, j.1, k.1, Nat.lt_succ_iff.mp i.2, Nat.lt_succ_iff.mp j.2, hk⟩
        left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
    rw [Fintype.card_congr e]; decide
  have hsχ : Real.sin (Real.pi / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
  have hcχ : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hsθ : Real.sin (Real.pi / 3) ≠ 0 := by rw [Real.sin_pi_div_three]; positivity
  have hcθ : Real.cos (Real.pi / 3) ≠ 0 := by rw [Real.cos_pi_div_three]; norm_num
  have hsφ : Real.sin (Real.pi / 6) ≠ 0 := by rw [Real.sin_pi_div_six]; norm_num
  have hcφ : Real.cos (Real.pi / 6) ≠ 0 := by rw [Real.cos_pi_div_six]; positivity
  have hne : Λ' ≠ Λ := fun h => by
    have := congrArg Sl3GTPattern.k22 h; simp [Λ, Λ', w] at this
  have htau : tauMat w Λ' Λ = -1 := by
    rw [tauMat_def, ite_t (by simp [Λ, Λ', w])]
    have ht : tFactor w 2 0 3 = 1 := by simp [tFactor_def, w, Nat.factorial]; norm_num
    have hr : racahTilde (Λ.d31_21 : ℤ) (Λ'.d31_21 : ℤ) (w.l32 - w.l31 - 1)
        (Λ.l21 + Λ.l22 + w.l33 - 1) (Λ.l11 - w.l31 - 1) (-(Λ.l21 + Λ.l22) - w.l31 - 1) = 1 := by
      rw [racahTilde_def]
      have h0 : Λ.d31_21 = 0 := by simp [Λ, d31_21_eq, w]
      have h0' : Λ'.d31_21 = 0 := by simp [Λ', d31_21_eq, w]
      rw [h0, h0', ite_t]
      · simp [Hypergeometric.racahPolynomial_zero]
      · simp only [Nat.cast_zero, le_refl, true_and, le_min_iff, l31_def, l32_def, l33_def,
          l11_def, l21_def, l22_def, Λ, w]
        norm_num
    rw [hr]
    simp only [Λ, Λ', Sl3GTPattern.highestT_k21, Sl3GTPattern.highestT_k22,
      Sl3GTPattern.highestT_k11, Sl3GTPattern.highest_k21, hwa, hwb]
    rw [ht]; norm_num
  have hrho : ∀ α : ℝ, rhoMat w α Λ Λ = Real.cos α ^ 2 := fun α => by
    rw [rhoMat_def, ite_t ⟨rfl, rfl⟩]
    dsimp only
    have hIcc : Finset.Icc (Λ.k11 + Λ.k11 - Λ.d21_22) (min Λ.k11 Λ.k11) = {2} := by
      simp [Λ, d21_22_eq, w]
    rw [hIcc, Finset.sum_singleton]
    simp [Λ, d21_22_eq, w]
  have hhyb : hybridMat w (Real.pi / 4) Λ' Λ = -Real.cos (Real.pi / 4) ^ 2 := by
    rw [hybridMat_def, Matrix.mul_apply, Finset.sum_eq_single Λ]
    · rw [htau, hrho]; ring
    · intro M _ hM
      by_cases h1 : M.k21 = Λ.k21 ∧ M.k22 = Λ.k22
      · by_cases h2 : Λ'.k22 + Λ'.k11 = M.k22 + M.k11 ∧ M.k21 + M.k22 + Λ'.k21 = Λ'.k11 + w.a
        · exact absurd (Sl3GTPattern.ext h1.1 h1.2 (by
            simp only [Λ, Λ', Sl3GTPattern.highest_k21, Sl3GTPattern.highest_k22,
              Sl3GTPattern.highest_k11, Sl3GTPattern.highestT_k21, Sl3GTPattern.highestT_k22,
              Sl3GTPattern.highestT_k11, hwa, hwb] at h1 h2 ⊢; omega)) hM
        · rw [tauMat_def, ite_f h2, zero_mul]
      · rw [rhoMat_def, ite_f h1, mul_zero]
    · exact fun hm => absurd (mem_univ _) hm
  refine ⟨w, Real.pi / 4, Real.pi / 3, Real.pi / 6, Λ', Λ, rfl, rfl, by simp [w], by simp [w],
    hcard, hsχ, hcχ, hsθ, hcθ, hsφ, hcφ, hne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((interlacing_iff_k Λ' Λ).mpr (by simp [Λ, Λ', w])).1
  · exact ((interlacing_iff_k Λ' Λ).mpr (by simp [Λ, Λ', w])).2
  · exact (sum2_iff_k Λ' Λ).mpr (by simp [Λ, Λ', w])
  · rw [htau]; norm_num
  · rw [hrho, Real.cos_pi_div_six]; positivity
  · rw [hhyb, Real.cos_pi_div_four]; norm_num

/-- Unconditional non-degenerate witness for symmetric (`w = ⟨2, 0⟩`) and dual-symmetric
(`w' = ⟨0, 2⟩`) representations, exhibiting nontrivial GT patterns with nonzero `tauMat` and
`sigmaMat` (via `coro_symmetric_racah_1row`, `coro_symmetric_racah_2row`, and `theo_symmetric`). -/
theorem nonvacuity_witness_symmetric :
    ∃ (w w' : Sl3Weight) (Λ₁ Λ₂ : Sl3GTPattern w) (M₁ M₂ : Sl3GTPattern w'),
      w.IsSymmetric ∧ 0 < w.a ∧
      w'.IsDualSymmetric ∧ 0 < w'.b ∧
      Λ₁ ≠ Λ₂ ∧ tauMat w Λ₁ Λ₂ ≠ 0 ∧
      sigmaMat w (Real.pi / 4) (Real.pi / 4) (Real.pi / 4) Λ₂ Λ₁ ≠ 0 ∧
      M₁ ≠ M₂ ∧ tauMat w' M₁ M₂ ≠ 0 := by
  let w : Sl3Weight := ⟨2, 0⟩
  let w' : Sl3Weight := ⟨0, 2⟩
  have hw : w.IsSymmetric := (Sl3Weight.isSymmetric_iff w).mpr rfl
  have hw' : w'.IsDualSymmetric := (Sl3Weight.isDualSymmetric_iff w').mpr rfl
  let Λ₁ : Sl3GTPattern w := ⟨2, 0, 1, by decide, by decide, by decide⟩
  let Λ₂ : Sl3GTPattern w := ⟨1, 0, 1, by decide, by decide, by decide⟩
  let M₁ : Sl3GTPattern w' := ⟨0, 0, 1, by decide, by decide, by decide⟩
  let M₂ : Sl3GTPattern w' := ⟨0, 1, 0, by decide, by decide, by decide⟩
  have htau1 : tauMat w Λ₁ Λ₂ = -(1 / 2 : ℝ) := by
    rw [coro_symmetric_racah_1row w hw Λ₁ Λ₂, ite_t]
    · simp [Λ₂, w, Nat.factorial]
    · simp only [Λ₁, Λ₂, w, l11_def, l21_def, l22_def, l32_def, l33_def]; norm_num
  have htau2 : tauMat w' M₁ M₂ = 1 := by
    rw [coro_symmetric_racah_2row w' hw' M₁ M₂, ite_t]
    · simp [M₁, M₂, w', Nat.factorial]
    · simp only [M₁, M₂, w', l11_def, l21_def, l22_def, l31_def, l32_def, l33_def]; norm_num
  have hsin : Real.sin (Real.pi / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hsp : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsig : sigmaMat w (Real.pi / 4) (Real.pi / 4) (Real.pi / 4) Λ₂ Λ₁ ≠ 0 := by
    rw [theo_symmetric w hw (Real.pi / 4) (Real.pi / 4) (Real.pi / 4)
      hsin hcos hsin hcos hsin hcos Λ₂ Λ₁]
    have hIcc : Finset.Icc (Λ₂.k21 - Λ₁.k21) Λ₂.k21 = {0, 1} := by decide
    rw [hIcc, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), hsp]
    have hk01 : krawtchouk 0 1 (1 / 2 : ℝ) 1 = 1 := by
      rw [krawtchouk_def]; simp [Hypergeometric.terminatingGeneralized_zero]
    have hk10 : krawtchouk 1 0 (1 / 2 : ℝ) 1 = 1 := by
      rw [krawtchouk_def]
      simp [Hypergeometric.terminatingGeneralized_def, Hypergeometric.generalizedCoeff_def,
        Finset.sum_range_succ, ascPochhammer_one]
    have hk11_2 : krawtchouk 1 1 (1 / 2 : ℝ) 2 = 0 := by
      rw [krawtchouk_def]
      simp [Hypergeometric.terminatingGeneralized_def, Hypergeometric.generalizedCoeff_def,
        Finset.sum_range_succ, ascPochhammer_one]
    have hk11_1 : krawtchouk 1 1 (1 / 2 : ℝ) 1 = -1 := by
      rw [krawtchouk_def]
      simp [Hypergeometric.terminatingGeneralized_def, Hypergeometric.generalizedCoeff_def,
        Finset.sum_range_succ, ascPochhammer_one]; norm_num
    have hk21_2 : krawtchouk 2 1 (1 / 2 : ℝ) 2 = -1 := by
      rw [krawtchouk_def]
      simp [Hypergeometric.terminatingGeneralized_def, Hypergeometric.generalizedCoeff_def,
        Finset.sum_range_succ, ascPochhammer_succ_right]; norm_num
    have hk12_2 : krawtchouk 1 2 (1 / 2 : ℝ) 2 = -1 := by
      rw [krawtchouk_def]
      simp [Hypergeometric.terminatingGeneralized_def, Hypergeometric.generalizedCoeff_def,
        Finset.sum_range_succ, ascPochhammer_one]; norm_num
    dsimp only [Λ₁, Λ₂, w]
    norm_num only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
    rw [hk01, hk10, hk11_2, hk11_1, hk21_2, hk12_2]
    simp only [symGriffithsF_def, Real.tan_pi_div_four, Real.cos_pi_div_four]
    norm_num [Nat.factorial]
  refine ⟨w, w', Λ₁, Λ₂, M₁, M₂, hw, by decide, hw', by decide, ?_, ?_, hsig, ?_, ?_⟩
  · intro h; have := congrArg Sl3GTPattern.k21 h; simp [Λ₁, Λ₂] at this
  · rw [htau1]; norm_num
  · intro h; have := congrArg Sl3GTPattern.k22 h; simp [M₁, M₂] at this
  · rw [htau2]; norm_num

/-- Unconditional non-degenerate witness for Section 8
(`SpecialRacahAlg ℚ ≃ₐ[ℚ] cartanCentralizer ℚ`): exhibits the explicit algebra isomorphism and
shows that `uJ ℚ, uJbar ℚ ∈ cartanCentralizer ℚ` do not commute, with `[uJ ℚ, uJbar ℚ] = uK ℚ ≠ 0`.
-/
theorem nonvacuity_witness_centralizer :
    Nonempty (SpecialRacahAlg ℚ ≃ₐ[ℚ] cartanCentralizer ℚ) ∧
    uJ ℚ ∈ cartanCentralizer ℚ ∧
    uJbar ℚ ∈ cartanCentralizer ℚ ∧
    uK ℚ ∈ cartanCentralizer ℚ ∧
    uJ ℚ * uJbar ℚ - uJbar ℚ * uJ ℚ = uK ℚ ∧
    uK ℚ ≠ 0 ∧
    uJ ℚ * uJbar ℚ ≠ uJbar ℚ * uJ ℚ := by
  have hK : uK ℚ ≠ 0 := by
    intro h0
    have hbv : coro_centralizer_basis ℚ (0, 0, 0, 0, 0, 0, true) = 0 := by
      apply Subtype.ext
      rw [coro_centralizer_basis_apply]
      simp [h0]
    exact (coro_centralizer_basis ℚ).ne_zero (0, 0, 0, 0, 0, 0, true) hbv
  refine ⟨⟨coro_centralizer_equiv ℚ⟩, uJ_mem_cartanCentralizer ℚ, uJbar_mem_cartanCentralizer ℚ,
    uK_mem_cartanCentralizer ℚ, (uK_def ℚ).symm, hK, fun hcomm => hK ?_⟩
  rw [uK_def, hcomm, sub_self]

end
end

end Papers.arxiv_2308_12809
