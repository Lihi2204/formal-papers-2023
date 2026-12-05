module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Michal Klein, Giovanni
   Palla, Marco Cuturi, "Unbalanced Low-rank Optimal Transport Solvers", arXiv:2305.19727 (v1),
   https://arxiv.org/abs/2305.19727v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19727.Duality

/-!
# Translation-Invariant Dual Objective and Inner Maximizer

This module formalizes the first part of Section 3.2 and Appendix C.3 of *Unbalanced Low-rank
Optimal Transport Solvers* (`arXiv:2305.19727v1`): the translation action on dual potentials,
boundedness-above of the translation-invariant dual objective, and the closed-form solution
and Bregman-gap uniqueness of the inner translation maximizer.

## Source correspondence

- `sections/contrib.tex`:
  - Section 3.2 `\label{sec:ulot-dyk}`, `\label{eq-dual-reformulated}` (lines 116–130):
    `shiftVec`, `outerSum_shiftVec`, `translatedDualObj`, `bddAbove_translatedDualObj`,
    `tiBarycenterDualObj`, `tiBarycenterDualObj_shiftVec`.
  - Proposition 2 `\label{prop-TI}`, `\label{eq:lambda2}` (lines 130–142):
    `tiC1`, `tiC2`, `tiDenom`, `tiLambda1`, `tiLambda2`, `tiLambda1Opt`, `tiLambda2Opt`,
    `translatedDualObj_le_tiLambdaOpt`, `isGreatest_translatedDualObj`,
    `translatedDualObj_eq_tiLambdaOpt_iff`.
- `sections/appendix.tex` (Appendix C.3, lines 312–357):
  `tiDenom_pos`, `tiLambda_linear_system`, `tiLambdaOpt_stationarity`,
  `translatedDualObj_sub_eq_bregman`.

## Formalization Notes

None (the `c₂` marginal typo counterexample lives in `TranslationDuality.lean`).
-/

public section

noncomputable section

open Real Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2305_19727

/-! ### 1. Translation Action and Translation-Invariant Dual Objective -/

section TranslationAction

variable {ι κ ρ : Type*}

/-- Uniform scalar shift `f + c 1_n` of a vector `f : ι → ℝ` by `c : ℝ`. -/
def shiftVec (f : ι → ℝ) (c : ℝ) (i : ι) : ℝ := f i + c

theorem shiftVec_def (f : ι → ℝ) (c : ℝ) : shiftVec f c = fun i ↦ f i + c := (rfl)

@[simp, grind =]
theorem shiftVec_apply (f : ι → ℝ) (c : ℝ) (i : ι) : shiftVec f c i = f i + c := (rfl)

/-- Shifting a vector by `0` leaves it unchanged. -/
@[simp]
theorem shiftVec_zero (f : ι → ℝ) : shiftVec f 0 = f := by
  funext i; simp only [shiftVec_apply, add_zero]

/-- Composition of scalar shifts `shiftVec (shiftVec f c₁) c₂ = shiftVec f (c₁ + c₂)`. -/
theorem shiftVec_shiftVec (f : ι → ℝ) (c₁ c₂ : ℝ) :
    shiftVec (shiftVec f c₁) c₂ = shiftVec f (c₁ + c₂) := by
  funext i; simp only [shiftVec_apply, add_assoc]

/-- Shifting a vector by `c` and then by `-c` recovers the original vector. -/
@[simp]
theorem shiftVec_neg_cancel (f : ι → ℝ) (c : ℝ) : shiftVec (shiftVec f c) (-c) = f := by
  rw [shiftVec_shiftVec, add_neg_cancel, shiftVec_zero]

/-- Opposite scalar shifts cancel inside the outer sum: `(f + c) ⊕ (h - c) = f ⊕ h`. -/
@[simp]
theorem outerSum_shiftVec (f : ι → ℝ) (h : ρ → ℝ) (c : ℝ) :
    outerSum (shiftVec f c) (shiftVec h (-c)) = outerSum f h := by
  ext i l; simp only [outerSum_apply, shiftVec_apply]; ring

variable [Fintype ι] [Fintype κ] [Fintype ρ]

/-- Dual objective evaluated at translated potentials `(f₁ + s₁, h₁ - s₁, f₂ + s₂, h₂ - s₂)`. -/
def translatedDualObj (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) (s₁ s₂ : ℝ) : ℝ :=
  barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
    (shiftVec f₁ s₁) (shiftVec h₁ (-s₁)) (shiftVec f₂ s₂) (shiftVec h₂ (-s₂))

theorem translatedDualObj_def (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) (s₁ s₂ : ℝ) :
    translatedDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ s₁ s₂ =
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (shiftVec f₁ s₁) (shiftVec h₁ (-s₁)) (shiftVec f₂ s₂) (shiftVec h₂ (-s₂)) := (rfl)

/-- Evaluating `translatedDualObj` at `(0, 0)` recovers `barycenterDualObj`. -/
@[simp]
theorem translatedDualObj_zero_zero (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    translatedDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ 0 0 =
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ := by
  simp only [translatedDualObj_def, neg_zero, shiftVec_zero]

/-- Additive equivariance of `translatedDualObj` under opposite scalar shifts. -/
theorem translatedDualObj_shiftVec (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) (c₁ c₂ s₁ s₂ : ℝ) :
    translatedDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (shiftVec f₁ c₁) (shiftVec h₁ (-c₁)) (shiftVec f₂ c₂) (shiftVec h₂ (-c₂)) s₁ s₂ =
      translatedDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ (c₁ + s₁) (c₂ + s₂) := by
  simp only [translatedDualObj_def, shiftVec_shiftVec, neg_add_rev, add_comm (-s₁) (-c₁),
    add_comm (-s₂) (-c₂)]

/-- Bounded-above guard for `(s₁, s₂) ↦ translatedDualObj ... s₁ s₂`. -/
theorem bddAbove_translatedDualObj {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
    {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃) (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    BddAbove (Set.range fun p : ℝ × ℝ ↦
      translatedDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ p.1 p.2) := by
  obtain ⟨M, hM⟩ := bddAbove_barycenterDualObj hγ hτ₁ hτ₂ ha hb hΞ₁ hΞ₂ hξ₃
  refine ⟨M, ?_⟩
  rintro _ ⟨⟨s₁, s₂⟩, rfl⟩
  dsimp only
  rw [translatedDualObj_def]
  exact hM ⟨(shiftVec f₁ s₁, shiftVec h₁ (-s₁), shiftVec f₂ s₂, shiftVec h₂ (-s₂)), rfl⟩

/-- Translation-invariant dual objective
`𝒟_TI(f₁, h₁, f₂, h₂) = sup_{s₁, s₂ ∈ ℝ} 𝒟(f₁ + s₁, h₁ - s₁, f₂ + s₂, h₂ - s₂)`. -/
def tiBarycenterDualObj (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) : ℝ :=
  sSup (Set.range fun p : ℝ × ℝ ↦
    translatedDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ p.1 p.2)

theorem tiBarycenterDualObj_def (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ = sSup (Set.range fun p : ℝ × ℝ ↦
      translatedDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ p.1 p.2) := (rfl)

/-- Translation invariance of `tiBarycenterDualObj` under opposite scalar shifts. -/
theorem tiBarycenterDualObj_shiftVec (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) (c₁ c₂ : ℝ) :
    tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (shiftVec f₁ c₁) (shiftVec h₁ (-c₁)) (shiftVec f₂ c₂) (shiftVec h₂ (-c₂)) =
      tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ := by
  rw [tiBarycenterDualObj_def, tiBarycenterDualObj_def]
  congr 1; ext v
  simp only [Set.mem_range, Prod.exists, translatedDualObj_shiftVec]
  exact ⟨fun ⟨s₁, s₂, h⟩ ↦ ⟨c₁ + s₁, c₂ + s₂, h⟩,
    fun ⟨s₁, s₂, h⟩ ↦ ⟨s₁ - c₁, s₂ - c₂, by simpa using h⟩⟩

end TranslationAction

/-! ### 2. Closed-Form Inner Translation Maximizer -/

section InnerMaximizer

variable {ι κ ρ : Type*}

/-- First log-ratio constant `c₁ = log(⟨exp(-f₁ / τ₁), a⟩ / ⟨exp(-γ(h₁ + h₂)), ξ⁽³⁾⟩)`. -/
def tiC1 [Fintype ι] [Fintype ρ] (γ τ₁ : ℝ) (a : ι → ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ h₂ : ρ → ℝ) : ℝ :=
  Real.log (((fun i ↦ Real.exp (-f₁ i / τ₁)) ⬝ᵥ a) /
    ((fun l ↦ Real.exp (-γ * (h₁ l + h₂ l))) ⬝ᵥ ξ₃))

theorem tiC1_def [Fintype ι] [Fintype ρ] (γ τ₁ : ℝ) (a : ι → ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ h₂ : ρ → ℝ) :
    tiC1 γ τ₁ a ξ₃ f₁ h₁ h₂ = Real.log (((fun i ↦ Real.exp (-f₁ i / τ₁)) ⬝ᵥ a) /
      ((fun l ↦ Real.exp (-γ * (h₁ l + h₂ l))) ⬝ᵥ ξ₃)) := (rfl)

/-- Second log-ratio constant `c₂ = log(⟨exp(-f₂ / τ₂), b⟩ / ⟨exp(-γ(h₁ + h₂)), ξ⁽³⁾⟩)`. -/
def tiC2 [Fintype κ] [Fintype ρ] (γ τ₂ : ℝ) (b : κ → ℝ) (ξ₃ : ρ → ℝ)
    (f₂ : κ → ℝ) (h₁ h₂ : ρ → ℝ) : ℝ :=
  Real.log (((fun j ↦ Real.exp (-f₂ j / τ₂)) ⬝ᵥ b) /
    ((fun l ↦ Real.exp (-γ * (h₁ l + h₂ l))) ⬝ᵥ ξ₃))

theorem tiC2_def [Fintype κ] [Fintype ρ] (γ τ₂ : ℝ) (b : κ → ℝ) (ξ₃ : ρ → ℝ)
    (f₂ : κ → ℝ) (h₁ h₂ : ρ → ℝ) :
    tiC2 γ τ₂ b ξ₃ f₂ h₁ h₂ = Real.log (((fun j ↦ Real.exp (-f₂ j / τ₂)) ⬝ᵥ b) /
      ((fun l ↦ Real.exp (-γ * (h₁ l + h₂ l))) ⬝ᵥ ξ₃)) := (rfl)

/-- Determinantal denominator `1 - τ₁ τ₂ / ((1 / γ + τ₁)(1 / γ + τ₂))` of the `2 × 2` system. -/
def tiDenom (γ τ₁ τ₂ : ℝ) : ℝ := 1 - τ₁ * τ₂ / ((1 / γ + τ₁) * (1 / γ + τ₂))

theorem tiDenom_def (γ τ₁ τ₂ : ℝ) :
    tiDenom γ τ₁ τ₂ = 1 - τ₁ * τ₂ / ((1 / γ + τ₁) * (1 / γ + τ₂)) := (rfl)

/-- Closed-form expression for the first optimal translation multiplier `λ₁⋆` in `(c₁, c₂)`. -/
def tiLambda1 (γ τ₁ τ₂ : ℝ) (c₁ c₂ : ℝ) : ℝ :=
  (tiDenom γ τ₁ τ₂)⁻¹ * ((τ₁ / γ) / (1 / γ + τ₁) * c₁ -
    (τ₁ / γ) / (1 / γ + τ₁) * (τ₂ / (1 / γ + τ₂)) * c₂)

theorem tiLambda1_def (γ τ₁ τ₂ : ℝ) (c₁ c₂ : ℝ) :
    tiLambda1 γ τ₁ τ₂ c₁ c₂ = (tiDenom γ τ₁ τ₂)⁻¹ * ((τ₁ / γ) / (1 / γ + τ₁) * c₁ -
      (τ₁ / γ) / (1 / γ + τ₁) * (τ₂ / (1 / γ + τ₂)) * c₂) := (rfl)

/-- Closed-form expression for the second optimal translation multiplier `λ₂⋆` in `(c₁, c₂)`. -/
def tiLambda2 (γ τ₁ τ₂ : ℝ) (c₁ c₂ : ℝ) : ℝ :=
  (tiDenom γ τ₁ τ₂)⁻¹ * ((τ₂ / γ) / (1 / γ + τ₂) * c₂ -
    (τ₁ / γ) / (1 / γ + τ₁) * (τ₂ / (1 / γ + τ₂)) * c₁)

theorem tiLambda2_def (γ τ₁ τ₂ : ℝ) (c₁ c₂ : ℝ) :
    tiLambda2 γ τ₁ τ₂ c₁ c₂ = (tiDenom γ τ₁ τ₂)⁻¹ * ((τ₂ / γ) / (1 / γ + τ₂) * c₂ -
      (τ₁ / γ) / (1 / γ + τ₁) * (τ₂ / (1 / γ + τ₂)) * c₁) := (rfl)

variable [Fintype ι] [Fintype κ] [Fintype ρ]

/-- Optimal first translation scalar `λ₁⋆(f₁, h₁, f₂, h₂)` for the inner problem of `𝒟_TI`. -/
def tiLambda1Opt (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) : ℝ :=
  tiLambda1 γ τ₁ τ₂ (tiC1 γ τ₁ a ξ₃ f₁ h₁ h₂) (tiC2 γ τ₂ b ξ₃ f₂ h₁ h₂)

theorem tiLambda1Opt_def (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂ =
      tiLambda1 γ τ₁ τ₂ (tiC1 γ τ₁ a ξ₃ f₁ h₁ h₂) (tiC2 γ τ₂ b ξ₃ f₂ h₁ h₂) := (rfl)

/-- Optimal second translation scalar `λ₂⋆(f₁, h₁, f₂, h₂)` for the inner problem of `𝒟_TI`. -/
def tiLambda2Opt (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) : ℝ :=
  tiLambda2 γ τ₁ τ₂ (tiC1 γ τ₁ a ξ₃ f₁ h₁ h₂) (tiC2 γ τ₂ b ξ₃ f₂ h₁ h₂)

theorem tiLambda2Opt_def (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂ =
      tiLambda2 γ τ₁ τ₂ (tiC1 γ τ₁ a ξ₃ f₁ h₁ h₂) (tiC2 γ τ₂ b ξ₃ f₂ h₁ h₂) := (rfl)

/-- Strict positivity of `tiDenom γ τ₁ τ₂` for `γ > 0`, `τ₁ > 0`, and `τ₂ > 0`. -/
theorem tiDenom_pos {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    0 < tiDenom γ τ₁ τ₂ := by
  have hγinv : 0 < 1 / γ := one_div_pos.mpr hγ
  have h1 : 0 < 1 / γ + τ₁ := add_pos hγinv hτ₁
  rw [tiDenom_def, sub_pos, div_lt_one (mul_pos h1 (add_pos hγinv hτ₂))]
  linarith [mul_pos hγinv (add_pos h1 hτ₂),
    show (1 / γ + τ₁) * (1 / γ + τ₂) - τ₁ * τ₂ = (1 / γ) * (1 / γ + τ₁ + τ₂) by ring]

/-- Unique solvability of the `2 × 2` translation stationarity linear system: for `γ, τ₁, τ₂ > 0`,
`s₁ γ (1 / γ + τ₁) / τ₁ = c₁ - γ s₂` and `s₂ γ (1 / γ + τ₂) / τ₂ = c₂ - γ s₁`
iff `s₁ = tiLambda1 γ τ₁ τ₂ c₁ c₂` and `s₂ = tiLambda2 γ τ₁ τ₂ c₁ c₂`. -/
theorem tiLambda_linear_system {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (c₁ c₂ s₁ s₂ : ℝ) :
    (s₁ * γ * ((1 / γ + τ₁) / τ₁) = c₁ - γ * s₂ ∧
      s₂ * γ * ((1 / γ + τ₂) / τ₂) = c₂ - γ * s₁) ↔
      (s₁ = tiLambda1 γ τ₁ τ₂ c₁ c₂ ∧ s₂ = tiLambda2 γ τ₁ τ₂ c₁ c₂) := by
  have hγ' := hγ.ne'; have hτ₁' := hτ₁.ne'; have hτ₂' := hτ₂.ne'
  have h1 : 1 / γ + τ₁ ≠ 0 := (add_pos (one_div_pos.mpr hγ) hτ₁).ne'
  have h2 : 1 / γ + τ₂ ≠ 0 := (add_pos (one_div_pos.mpr hγ) hτ₂).ne'
  have hd : tiDenom γ τ₁ τ₂ ≠ 0 := (tiDenom_pos hγ hτ₁ hτ₂).ne'
  constructor
  · rintro ⟨heq1, heq2⟩
    have hc1 : c₁ = s₁ * γ * ((1 / γ + τ₁) / τ₁) + γ * s₂ := by linarith
    have hc2 : c₂ = s₂ * γ * ((1 / γ + τ₂) / τ₂) + γ * s₁ := by linarith
    constructor <;> apply mul_left_cancel₀ hd
    · rw [tiLambda1_def, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, tiDenom_def, hc1, hc2]
      field_simp; ring
    · rw [tiLambda2_def, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, tiDenom_def, hc1, hc2]
      field_simp; ring
  · rintro ⟨rfl, rfl⟩
    have hs1 : tiDenom γ τ₁ τ₂ * tiLambda1 γ τ₁ τ₂ c₁ c₂ = (τ₁ / γ) / (1 / γ + τ₁) * c₁ -
        (τ₁ / γ) / (1 / γ + τ₁) * (τ₂ / (1 / γ + τ₂)) * c₂ := by
      rw [tiLambda1_def, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
    have hs2 : tiDenom γ τ₁ τ₂ * tiLambda2 γ τ₁ τ₂ c₁ c₂ = (τ₂ / γ) / (1 / γ + τ₂) * c₂ -
        (τ₁ / γ) / (1 / γ + τ₁) * (τ₂ / (1 / γ + τ₂)) * c₁ := by
      rw [tiLambda2_def, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
    constructor <;> apply mul_left_cancel₀ hd
    · rw [← mul_assoc, ← mul_assoc, hs1, mul_sub, mul_left_comm (tiDenom ..) γ, hs2, tiDenom_def]
      field_simp; ring
    · rw [← mul_assoc, ← mul_assoc, hs2, mul_sub, mul_left_comm (tiDenom ..) γ, hs1, tiDenom_def]
      field_simp; ring

/-- First-order exponential stationarity equations satisfied by
`(tiLambda1Opt, tiLambda2Opt)`. -/
theorem tiLambdaOpt_stationarity [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) {a : ι → ℝ} {b : κ → ℝ}
    {ξ₃ : ρ → ℝ} (ha : IsPosVec a) (hb : IsPosVec b) (hξ₃ : IsPosVec ξ₃)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    Real.exp (-tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂ / τ₁) *
        ((fun i ↦ Real.exp (-f₁ i / τ₁)) ⬝ᵥ a) =
      Real.exp (γ * (tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂ +
          tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂)) *
        ((fun l ↦ Real.exp (-γ * (h₁ l + h₂ l))) ⬝ᵥ ξ₃) ∧
    Real.exp (-tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂ / τ₂) *
        ((fun j ↦ Real.exp (-f₂ j / τ₂)) ⬝ᵥ b) =
      Real.exp (γ * (tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂ +
          tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂)) *
        ((fun l ↦ Real.exp (-γ * (h₁ l + h₂ l))) ⬝ᵥ ξ₃) := by
  set c₁ := tiC1 γ τ₁ a ξ₃ f₁ h₁ h₂; set c₂ := tiC2 γ τ₂ b ξ₃ f₂ h₁ h₂
  set s₁Star := tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂
  set s₂Star := tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂
  set A₁ := (fun i ↦ Real.exp (-f₁ i / τ₁)) ⬝ᵥ a
  set A₂ := (fun j ↦ Real.exp (-f₂ j / τ₂)) ⬝ᵥ b
  set B := (fun l ↦ Real.exp (-γ * (h₁ l + h₂ l))) ⬝ᵥ ξ₃
  have hA₁ : 0 < A₁ := dotProduct_exp_pos (fun i ↦ -f₁ i / τ₁) ha
  have hA₂ : 0 < A₂ := dotProduct_exp_pos (fun j ↦ -f₂ j / τ₂) hb
  have hB : 0 < B := dotProduct_exp_pos (fun l ↦ -γ * (h₁ l + h₂ l)) hξ₃
  have ⟨h1, h2⟩ := (tiLambda_linear_system hγ hτ₁ hτ₂ c₁ c₂ s₁Star s₂Star).mpr
    ⟨tiLambda1Opt_def .., tiLambda2Opt_def ..⟩
  have hγ' := hγ.ne'; have hτ₁' := hτ₁.ne'; have hτ₂' := hτ₂.ne'
  have hlin1 : -s₁Star / τ₁ + c₁ = γ * (s₁Star + s₂Star) := by
    rw [show c₁ = s₁Star * γ * ((1 / γ + τ₁) / τ₁) + γ * s₂Star by linarith]; field_simp; ring
  have hlin2 : -s₂Star / τ₂ + c₂ = γ * (s₁Star + s₂Star) := by
    rw [show c₂ = s₂Star * γ * ((1 / γ + τ₂) / τ₂) + γ * s₁Star by linarith]; field_simp; ring
  have hexp_c₁ : Real.exp c₁ = A₁ / B := by
    rw [show c₁ = Real.log (A₁ / B) from tiC1_def .., Real.exp_log (div_pos hA₁ hB)]
  have hexp_c₂ : Real.exp c₂ = A₂ / B := by
    rw [show c₂ = Real.log (A₂ / B) from tiC2_def .., Real.exp_log (div_pos hA₂ hB)]
  constructor
  · have h := congr_arg Real.exp hlin1; rw [Real.exp_add, hexp_c₁] at h
    rw [← div_mul_cancel₀ A₁ hB.ne', ← mul_assoc, h]
  · have h := congr_arg Real.exp hlin2; rw [Real.exp_add, hexp_c₂] at h
    rw [← div_mul_cancel₀ A₂ hB.ne', ← mul_assoc, h]

private lemma dotProduct_const_mul_sub_one {α : Type*} [Fintype α] (s : ℝ) (u z : α → ℝ) :
    (fun i ↦ s * u i - 1) ⬝ᵥ z = s * (u ⬝ᵥ z) - (fun _ ↦ 1) ⬝ᵥ z := by
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma translatedDualObj_sub_translatedDualObj {γ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁)
    (hτ₂ : 0 < τ₂) {a : ι → ℝ} {b : κ → ℝ} (ha : IsPosVec a) (hb : IsPosVec b)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) (s₁' s₂' s₁ s₂ : ℝ) :
    translatedDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ s₁' s₂' -
      translatedDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ s₁ s₂ =
      τ₁ * (Real.exp (-s₁ / τ₁) - Real.exp (-s₁' / τ₁)) *
        ((fun i ↦ Real.exp (-f₁ i / τ₁)) ⬝ᵥ a) +
      τ₂ * (Real.exp (-s₂ / τ₂) - Real.exp (-s₂' / τ₂)) *
        ((fun j ↦ Real.exp (-f₂ j / τ₂)) ⬝ᵥ b) +
      (1 / γ) * (Real.exp (γ * (s₁ + s₂)) - Real.exp (γ * (s₁' + s₂'))) *
        ((fun l ↦ Real.exp (-γ * (h₁ l + h₂ l))) ⬝ᵥ ξ₃) := by
  simp only [translatedDualObj_def, barycenterDualObj_def]
  rw [klPenaltyConj_eq ha hτ₁ (-shiftVec f₁ s₁'), klPenaltyConj_eq ha hτ₁ (-shiftVec f₁ s₁),
    klPenaltyConj_eq hb hτ₂ (-shiftVec f₂ s₂'), klPenaltyConj_eq hb hτ₂ (-shiftVec f₂ s₂)]
  have hΞ₁ (s : ℝ) :
      (Matrix.of fun i l ↦ Real.exp (γ * (shiftVec f₁ s i + shiftVec h₁ (-s) l)) - 1) =
        Matrix.of fun i l ↦ Real.exp (γ * (f₁ i + h₁ l)) - 1 := by
    ext i l; simp only [Matrix.of_apply, shiftVec_apply]; ring_nf
  have hΞ₂ (s : ℝ) :
      (Matrix.of fun j l ↦ Real.exp (γ * (shiftVec f₂ s j + shiftVec h₂ (-s) l)) - 1) =
        Matrix.of fun j l ↦ Real.exp (γ * (f₂ j + h₂ l)) - 1 := by
    ext j l; simp only [Matrix.of_apply, shiftVec_apply]; ring_nf
  have hf₁ (s : ℝ) : (fun i ↦ Real.exp ((-shiftVec f₁ s) i / τ₁) - 1) =
      fun i ↦ Real.exp (-s / τ₁) * Real.exp (-f₁ i / τ₁) - 1 := by
    funext i; simp only [Pi.neg_apply, shiftVec_apply, ← Real.exp_add]; congr 2; ring
  have hf₂ (s : ℝ) : (fun j ↦ Real.exp ((-shiftVec f₂ s) j / τ₂) - 1) =
      fun j ↦ Real.exp (-s / τ₂) * Real.exp (-f₂ j / τ₂) - 1 := by
    funext j; simp only [Pi.neg_apply, shiftVec_apply, ← Real.exp_add]; congr 2; ring
  have hh (t₁ t₂ : ℝ) :
      (fun l ↦ Real.exp (-γ * (shiftVec h₁ (-t₁) l + shiftVec h₂ (-t₂) l)) - 1) =
        fun l ↦ Real.exp (γ * (t₁ + t₂)) * Real.exp (-γ * (h₁ l + h₂ l)) - 1 := by
    funext l; simp only [shiftVec_apply, ← Real.exp_add]; congr 2; ring
  rw [hΞ₁ s₁', hΞ₁ s₁, hΞ₂ s₂', hΞ₂ s₂, hf₁ s₁', hf₁ s₁, hf₂ s₂', hf₂ s₂, hh s₁' s₂', hh s₁ s₂]
  simp only [dotProduct_const_mul_sub_one]; ring

/-- Exact Bregman-divergence decomposition of the inner objective gap
`translatedDualObj ... s₁⋆ s₂⋆ - translatedDualObj ... s₁ s₂`. -/
theorem translatedDualObj_sub_eq_bregman [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) {a : ι → ℝ} {b : κ → ℝ}
    {ξ₃ : ρ → ℝ} (ha : IsPosVec a) (hb : IsPosVec b) (hξ₃ : IsPosVec ξ₃)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ)
    (s₁ s₂ : ℝ) :
    let s₁Star := tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂
    let s₂Star := tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂
    let MStar :=
      Real.exp (γ * (s₁Star + s₂Star)) * ((fun l ↦ Real.exp (-γ * (h₁ l + h₂ l))) ⬝ᵥ ξ₃)
    let δ₁ := s₁ - s₁Star; let δ₂ := s₂ - s₂Star
    translatedDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ s₁Star s₂Star -
      translatedDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ s₁ s₂ = MStar *
        (τ₁ * (Real.exp (-δ₁ / τ₁) - 1 - (-δ₁ / τ₁)) +
          τ₂ * (Real.exp (-δ₂ / τ₂) - 1 - (-δ₂ / τ₂)) +
          (1 / γ) * (Real.exp (γ * (δ₁ + δ₂)) - 1 - γ * (δ₁ + δ₂))) := by
  dsimp only
  have ⟨hstat1, hstat2⟩ := tiLambdaOpt_stationarity hγ hτ₁ hτ₂ ha hb hξ₃ f₁ h₁ f₂ h₂
  set s₁Star := tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂
  set s₂Star := tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂
  set B := (fun l ↦ Real.exp (-γ * (h₁ l + h₂ l))) ⬝ᵥ ξ₃
  set MStar := Real.exp (γ * (s₁Star + s₂Star)) * B
  set δ₁ := s₁ - s₁Star; set δ₂ := s₂ - s₂Star
  rw [translatedDualObj_sub_translatedDualObj hτ₁ hτ₂ ha hb Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂
    s₁Star s₂Star s₁ s₂]
  have hterm1 : (Real.exp (-s₁ / τ₁) - Real.exp (-s₁Star / τ₁)) *
      ((fun i ↦ Real.exp (-f₁ i / τ₁)) ⬝ᵥ a) = (Real.exp (-δ₁ / τ₁) - 1) * MStar := by
    rw [show Real.exp (-s₁ / τ₁) = Real.exp (-δ₁ / τ₁) * Real.exp (-s₁Star / τ₁) from by
      rw [← Real.exp_add]; congr 1; dsimp only [δ₁]; ring, ← hstat1]; ring
  have hterm2 : (Real.exp (-s₂ / τ₂) - Real.exp (-s₂Star / τ₂)) *
      ((fun j ↦ Real.exp (-f₂ j / τ₂)) ⬝ᵥ b) = (Real.exp (-δ₂ / τ₂) - 1) * MStar := by
    rw [show Real.exp (-s₂ / τ₂) = Real.exp (-δ₂ / τ₂) * Real.exp (-s₂Star / τ₂) from by
      rw [← Real.exp_add]; congr 1; dsimp only [δ₂]; ring, ← hstat2]; ring
  have hterm3 : (Real.exp (γ * (s₁ + s₂)) - Real.exp (γ * (s₁Star + s₂Star))) * B =
      (Real.exp (γ * (δ₁ + δ₂)) - 1) * MStar := by
    rw [show Real.exp (γ * (s₁ + s₂)) = Real.exp (γ * (δ₁ + δ₂)) *
      Real.exp (γ * (s₁Star + s₂Star)) from by
      rw [← Real.exp_add]; congr 1; dsimp only [δ₁, δ₂]; ring]
    dsimp only [MStar]; ring
  have hcancel : τ₁ * (-δ₁ / τ₁) + τ₂ * (-δ₂ / τ₂) + (1 / γ) * (γ * (δ₁ + δ₂)) = 0 := by
    have := hγ.ne'; have := hτ₁.ne'; have := hτ₂.ne'; field_simp; ring
  rw [mul_assoc τ₁, hterm1, mul_assoc τ₂, hterm2, mul_assoc (1 / γ), hterm3]
  linear_combination MStar * hcancel

/-- Global maximality of `(tiLambda1Opt, tiLambda2Opt)` for `translatedDualObj`. -/
theorem translatedDualObj_le_tiLambdaOpt [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) {a : ι → ℝ} {b : κ → ℝ}
    {ξ₃ : ρ → ℝ} (ha : IsPosVec a) (hb : IsPosVec b) (hξ₃ : IsPosVec ξ₃)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ)
    (s₁ s₂ : ℝ) :
    translatedDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ s₁ s₂ ≤
      translatedDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂
        (tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂) (tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂) := by
  rw [← sub_nonneg,
    translatedDualObj_sub_eq_bregman hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁ h₁ f₂ h₂ s₁ s₂]
  have hM : 0 < Real.exp (γ * (tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂ +
      tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂)) *
      ((fun l ↦ Real.exp (-γ * (h₁ l + h₂ l))) ⬝ᵥ ξ₃) :=
    mul_pos (Real.exp_pos _) (dotProduct_exp_pos (fun l ↦ -γ * (h₁ l + h₂ l)) hξ₃)
  exact mul_nonneg hM.le (add_nonneg (add_nonneg
    (mul_nonneg hτ₁.le (exp_sub_one_sub_nonneg _))
    (mul_nonneg hτ₂.le (exp_sub_one_sub_nonneg _)))
    (mul_nonneg (one_div_nonneg.mpr hγ.le) (exp_sub_one_sub_nonneg _)))

/-- The inner translation problem `translatedDualObj` attains its greatest value at
`(tiLambda1Opt, tiLambda2Opt)`. -/
theorem isGreatest_translatedDualObj [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) {a : ι → ℝ} {b : κ → ℝ}
    {ξ₃ : ρ → ℝ} (ha : IsPosVec a) (hb : IsPosVec b) (hξ₃ : IsPosVec ξ₃)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    IsGreatest (Set.range fun p : ℝ × ℝ ↦
        translatedDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ p.1 p.2)
      (translatedDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂
        (tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂)
        (tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂)) :=
  ⟨⟨(_, _), rfl⟩, fun _ ⟨⟨s₁, s₂⟩, h⟩ ↦ h ▸
    translatedDualObj_le_tiLambdaOpt hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁ h₁ f₂ h₂ s₁ s₂⟩

/-- Strict uniqueness of `(tiLambda1Opt, tiLambda2Opt)` as the maximizer of
`translatedDualObj`. -/
theorem translatedDualObj_eq_tiLambdaOpt_iff [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) {a : ι → ℝ} {b : κ → ℝ}
    {ξ₃ : ρ → ℝ} (ha : IsPosVec a) (hb : IsPosVec b) (hξ₃ : IsPosVec ξ₃)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ)
    (s₁ s₂ : ℝ) :
    translatedDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ s₁ s₂ =
      translatedDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂
        (tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂) (tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂) ↔
      s₁ = tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂ ∧
        s₂ = tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂ := by
  constructor
  · intro heq
    have hsub := sub_eq_zero.mpr heq.symm
    rw [translatedDualObj_sub_eq_bregman hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁ h₁ f₂ h₂ s₁ s₂] at hsub
    set s₁Star := tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂
    set s₂Star := tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂
    set δ₁ := s₁ - s₁Star; set δ₂ := s₂ - s₂Star
    have hM : 0 < Real.exp (γ * (s₁Star + s₂Star)) *
        ((fun l ↦ Real.exp (-γ * (h₁ l + h₂ l))) ⬝ᵥ ξ₃) :=
      mul_pos (Real.exp_pos _) (dotProduct_exp_pos (fun l ↦ -γ * (h₁ l + h₂ l)) hξ₃)
    have hsum_zero := (mul_eq_zero.mp hsub).resolve_left hM.ne'
    have ht1 := mul_nonneg hτ₁.le (exp_sub_one_sub_nonneg (-δ₁ / τ₁))
    have ht2 := mul_nonneg hτ₂.le (exp_sub_one_sub_nonneg (-δ₂ / τ₂))
    have ht3 := mul_nonneg (one_div_nonneg.mpr hγ.le) (exp_sub_one_sub_nonneg (γ * (δ₁ + δ₂)))
    have hδ1 := (div_eq_zero_iff.mp ((exp_sub_one_sub_eq_zero_iff _).mp ((mul_eq_zero.mp
      (by linarith : τ₁ * (Real.exp (-δ₁ / τ₁) - 1 - (-δ₁ / τ₁)) = 0)).resolve_left
        hτ₁.ne'))).resolve_right hτ₁.ne'
    have hδ2 := (div_eq_zero_iff.mp ((exp_sub_one_sub_eq_zero_iff _).mp ((mul_eq_zero.mp
      (by linarith : τ₂ * (Real.exp (-δ₂ / τ₂) - 1 - (-δ₂ / τ₂)) = 0)).resolve_left
        hτ₂.ne'))).resolve_right hτ₂.ne'
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩; rfl

end InnerMaximizer

end Papers.arxiv_2305_19727
