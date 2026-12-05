module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2308_05082.DiscreteStencils
public import Papers.arxiv_2308_05082.DiscreteSymmetricCriticality

/-!
# Discrete Variational Gauge Freedom

This module formalizes discrete variational gauge freedom for 3-point and 4-point discrete
Lagrangians (`Appendix.tex` lines 15–21, `rem:gaugeLd34`, `eq:gaugeLd3`) and applies it to the
3-point discrete wave Lagrangian `discreteWaveLd`.

## Main declarations

* `Papers.arxiv_2308_05082.discreteGauge3pt`,
  `Papers.arxiv_2308_05082.discreteGauge3pt_zero`: 3-point discrete divergence.
* `Papers.arxiv_2308_05082.discreteGauge4pt`,
  `Papers.arxiv_2308_05082.discreteGauge4pt_zero`: 4-point edge-flux discrete divergence.
* `Papers.arxiv_2308_05082.del3ptStencil_discreteGauge3pt_eq_zero`,
  `Papers.arxiv_2308_05082.del3ptStencil_add_discreteGauge3pt`,
  `Papers.arxiv_2308_05082.del3ptStencil_eq_of_sub_eq_discreteGauge3pt`: exact annihilation and
  invariance of `del3ptStencil` under `discreteGauge3pt`.
* `Papers.arxiv_2308_05082.del4ptStencil_discreteGauge4pt_eq_zero`,
  `Papers.arxiv_2308_05082.del4ptStencil_add_discreteGauge4pt`,
  `Papers.arxiv_2308_05082.del4ptStencil_eq_of_sub_eq_discreteGauge4pt`: exact annihilation and
  invariance of `del4ptStencil` under `discreteGauge4pt`.
* `Papers.arxiv_2308_05082.del3ptStencil_discreteWaveLd_add_gauge`: gauge invariance of
  `discreteWaveLd`.

## Source correspondence

* `Appendix.tex`: Section A.1, `rem:gaugeLd34` (`eq:gaugeLd3`, lines 15–21).

## Formalization Notes

None.
-/

@[expose] public section

open ContinuousLinearMap

namespace Papers.arxiv_2308_05082

/-! ### 1. Discrete Divergences (3-Point and 4-Point) -/

section DiscreteGaugeDefs

/-- The 3-point discrete divergence `χ₁(a) - χ₁(b) + χ₂(a) - χ₂(c) + χ₃(b) - χ₃(c)` on
`p = (a, b, c) : E × E × E` representing gauge freedom of 3-point discrete Lagrangians. -/
def discreteGauge3pt {E : Type*} (χ₁ χ₂ χ₃ : E → ℝ) (p : E × E × E) : ℝ :=
  χ₁ p.1 - χ₁ p.2.1 + χ₂ p.1 - χ₂ p.2.2 + χ₃ p.2.1 - χ₃ p.2.2

theorem discreteGauge3pt_def {E : Type*} (χ₁ χ₂ χ₃ : E → ℝ) (p : E × E × E) :
    discreteGauge3pt χ₁ χ₂ χ₃ p =
      χ₁ p.1 - χ₁ p.2.1 + χ₂ p.1 - χ₂ p.2.2 + χ₃ p.2.1 - χ₃ p.2.2 := rfl

@[simp]
theorem discreteGauge3pt_zero {E : Type*} (p : E × E × E) :
    discreteGauge3pt (0 : E → ℝ) 0 0 p = 0 := by simp [discreteGauge3pt_def]

/-- The 4-point discrete divergence `φ₁(a, c) - φ₁(b, d) + φ₂(a, b) - φ₂(c, d)` on
`p = (a, b, c, d) : E × E × E × E` representing edge-flux gauge freedom on quad cells. -/
def discreteGauge4pt {E : Type*} (φ₁ φ₂ : E × E → ℝ) (p : E × E × E × E) : ℝ :=
  φ₁ (p.1, p.2.2.1) - φ₁ (p.2.1, p.2.2.2) + φ₂ (p.1, p.2.1) - φ₂ (p.2.2.1, p.2.2.2)

theorem discreteGauge4pt_def {E : Type*} (φ₁ φ₂ : E × E → ℝ) (p : E × E × E × E) :
    discreteGauge4pt φ₁ φ₂ p =
      φ₁ (p.1, p.2.2.1) - φ₁ (p.2.1, p.2.2.2) + φ₂ (p.1, p.2.1) - φ₂ (p.2.2.1, p.2.2.2) := rfl

@[simp]
theorem discreteGauge4pt_zero {E : Type*} (p : E × E × E × E) :
    discreteGauge4pt (0 : E × E → ℝ) 0 p = 0 := by simp [discreteGauge4pt_def]

end DiscreteGaugeDefs

/-! ### 2. Stencil Annihilation and Gauge Invariance -/

section DiscreteGaugeFreedom

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma differentiable_discreteGauge3pt {χ₁ χ₂ χ₃ : E → ℝ}
    (hχ₁ : Differentiable ℝ χ₁) (hχ₂ : Differentiable ℝ χ₂) (hχ₃ : Differentiable ℝ χ₃) :
    Differentiable ℝ (discreteGauge3pt χ₁ χ₂ χ₃) := by
  rw [funext (discreteGauge3pt_def χ₁ χ₂ χ₃)]; fun_prop

private lemma differentiable_discreteGauge4pt {φ₁ φ₂ : E × E → ℝ}
    (hφ₁ : Differentiable ℝ φ₁) (hφ₂ : Differentiable ℝ φ₂) :
    Differentiable ℝ (discreteGauge4pt φ₁ φ₂) := by
  rw [funext (discreteGauge4pt_def φ₁ φ₂)]; fun_prop

private lemma del3ptStencil_add {Ld₁ Ld₂ : E × E × E → ℝ}
    (hLd₁ : Differentiable ℝ Ld₁) (hLd₂ : Differentiable ℝ Ld₂) (U : ℤ → ℤ → E) (i j : ℤ) :
    del3ptStencil (fun p ↦ Ld₁ p + Ld₂ p) U i j =
      del3ptStencil Ld₁ U i j + del3ptStencil Ld₂ U i j := by
  rw [del3ptStencil_def, del3ptStencil_def, del3ptStencil_def]
  have hd₁ : DifferentiableAt ℝ (fun y : E ↦ Ld₁ (y, U (i + 1) j, U i (j + 1)) +
      Ld₁ (U (i - 1) j, y, U (i - 1) (j + 1)) + Ld₁ (U i (j - 1), U (i + 1) (j - 1), y))
      (U i j) := by fun_prop
  have hd₂ : DifferentiableAt ℝ (fun y : E ↦ Ld₂ (y, U (i + 1) j, U i (j + 1)) +
      Ld₂ (U (i - 1) j, y, U (i - 1) (j + 1)) + Ld₂ (U i (j - 1), U (i + 1) (j - 1), y))
      (U i j) := by fun_prop
  rw [← (hd₁.hasFDerivAt.fun_add hd₂.hasFDerivAt).fderiv]
  exact congrArg (fun f ↦ fderiv ℝ f (U i j)) (funext fun _ ↦ by ring)

private lemma del3ptStencil_neg {Ld : E × E × E → ℝ} (hLd : Differentiable ℝ Ld)
    (U : ℤ → ℤ → E) (i j : ℤ) :
    del3ptStencil (-Ld) U i j = -del3ptStencil Ld U i j := by
  rw [del3ptStencil_def, del3ptStencil_def]
  have hd : DifferentiableAt ℝ (fun y : E ↦ Ld (y, U (i + 1) j, U i (j + 1)) +
      Ld (U (i - 1) j, y, U (i - 1) (j + 1)) + Ld (U i (j - 1), U (i + 1) (j - 1), y))
      (U i j) := by fun_prop
  rw [← hd.hasFDerivAt.fun_neg.fderiv]
  exact congrArg (fun f ↦ fderiv ℝ f (U i j)) (funext fun _ ↦ by simp only [Pi.neg_apply]; ring)

/-- The 7-point discrete Euler--Lagrange stencil identically annihilates every 3-point discrete
divergence `discreteGauge3pt χ₁ χ₂ χ₃` for differentiable `χ₁, χ₂, χ₃ : E → ℝ`. -/
theorem del3ptStencil_discreteGauge3pt_eq_zero {χ₁ χ₂ χ₃ : E → ℝ}
    (hχ₁ : Differentiable ℝ χ₁) (hχ₂ : Differentiable ℝ χ₂) (hχ₃ : Differentiable ℝ χ₃)
    (U : ℤ → ℤ → E) (i j : ℤ) :
    del3ptStencil (discreteGauge3pt χ₁ χ₂ χ₃) U i j = 0 := by
  rw [del3ptStencil_def]
  let x₀ := U i j
  let c₀ : ℝ := (-χ₁ (U (i + 1) j) - χ₂ (U i (j + 1)) + χ₃ (U (i + 1) j) - χ₃ (U i (j + 1))) +
    (χ₁ (U (i - 1) j) + χ₂ (U (i - 1) j) - χ₂ (U (i - 1) (j + 1)) - χ₃ (U (i - 1) (j + 1))) +
    (χ₁ (U i (j - 1)) - χ₁ (U (i + 1) (j - 1)) + χ₂ (U i (j - 1)) + χ₃ (U (i + 1) (j - 1)))
  have hsum := (((((hχ₁ x₀).hasFDerivAt.fun_add (hχ₂ x₀).hasFDerivAt).fun_add
    ((hχ₁ x₀).hasFDerivAt.fun_neg.fun_add (hχ₃ x₀).hasFDerivAt)).fun_add
    ((hχ₂ x₀).hasFDerivAt.fun_neg.fun_sub (hχ₃ x₀).hasFDerivAt)).add_const c₀)
  rw [show (fun y : E ↦ (((χ₁ y + χ₂ y) + (-χ₁ y + χ₃ y)) + (-χ₂ y - χ₃ y)) + c₀) =
      fun y ↦ discreteGauge3pt χ₁ χ₂ χ₃ (y, U (i + 1) j, U i (j + 1)) +
        discreteGauge3pt χ₁ χ₂ χ₃ (U (i - 1) j, y, U (i - 1) (j + 1)) +
        discreteGauge3pt χ₁ χ₂ χ₃ (U i (j - 1), U (i + 1) (j - 1), y) from
      funext fun y ↦ by dsimp only [c₀]; simp only [discreteGauge3pt_def]; ring] at hsum
  rw [hsum.fderiv]; ext v; simp only [add_apply, sub_apply, neg_apply, zero_apply]; ring

/-- Adding `discreteGauge3pt χ₁ χ₂ χ₃` to a differentiable 3-point discrete Lagrangian `Ld` leaves
`del3ptStencil` unchanged. -/
theorem del3ptStencil_add_discreteGauge3pt {Ld : E × E × E → ℝ} {χ₁ χ₂ χ₃ : E → ℝ}
    (hLd : Differentiable ℝ Ld)
    (hχ₁ : Differentiable ℝ χ₁) (hχ₂ : Differentiable ℝ χ₂) (hχ₃ : Differentiable ℝ χ₃)
    (U : ℤ → ℤ → E) (i j : ℤ) :
    del3ptStencil (fun p ↦ Ld p + discreteGauge3pt χ₁ χ₂ χ₃ p) U i j = del3ptStencil Ld U i j := by
  rw [del3ptStencil_add hLd (differentiable_discreteGauge3pt hχ₁ hχ₂ hχ₃),
    del3ptStencil_discreteGauge3pt_eq_zero hχ₁ hχ₂ hχ₃, add_zero]

/-- Two differentiable 3-point discrete Lagrangians `Ld₁` and `Ld₂` whose difference equals
`discreteGauge3pt χ₁ χ₂ χ₃` (for differentiable `χ₁, χ₂, χ₃`) yield identical 7-point discrete
Euler--Lagrange equations everywhere on the lattice (`rem:gaugeLd34`, `\eqref{eq:gaugeLd3}`). -/
theorem del3ptStencil_eq_of_sub_eq_discreteGauge3pt {Ld₁ Ld₂ : E × E × E → ℝ} {χ₁ χ₂ χ₃ : E → ℝ}
    (hLd₁ : Differentiable ℝ Ld₁) (hLd₂ : Differentiable ℝ Ld₂)
    (hχ₁ : Differentiable ℝ χ₁) (hχ₂ : Differentiable ℝ χ₂) (hχ₃ : Differentiable ℝ χ₃)
    (hsub : ∀ p : E × E × E, Ld₁ p - Ld₂ p = discreteGauge3pt χ₁ χ₂ χ₃ p)
    (U : ℤ → ℤ → E) (i j : ℤ) :
    del3ptStencil Ld₁ U i j = del3ptStencil Ld₂ U i j := by
  have h0 : del3ptStencil (fun p ↦ Ld₁ p + (-Ld₂) p) U i j = 0 := by
    rw [show (fun p ↦ Ld₁ p + (-Ld₂) p) = discreteGauge3pt χ₁ χ₂ χ₃ from
        funext fun p ↦ by rw [Pi.neg_apply, ← sub_eq_add_neg, hsub p],
      del3ptStencil_discreteGauge3pt_eq_zero hχ₁ hχ₂ hχ₃]
  rw [del3ptStencil_add hLd₁ hLd₂.neg, del3ptStencil_neg hLd₂, add_neg_eq_zero] at h0
  exact h0

private lemma del4ptStencil_add {Ld₁ Ld₂ : E × E × E × E → ℝ}
    (hLd₁ : Differentiable ℝ Ld₁) (hLd₂ : Differentiable ℝ Ld₂) (U : ℤ → ℤ → E) (i j : ℤ) :
    del4ptStencil (fun p ↦ Ld₁ p + Ld₂ p) U i j =
      del4ptStencil Ld₁ U i j + del4ptStencil Ld₂ U i j := by
  rw [del4ptStencil_def, del4ptStencil_def, del4ptStencil_def]
  have hd₁ : DifferentiableAt ℝ (fun y : E ↦
      Ld₁ (y, U (i + 1) j, U i (j + 1), U (i + 1) (j + 1)) +
      Ld₁ (U (i - 1) j, y, U (i - 1) (j + 1), U i (j + 1)) +
      Ld₁ (U i (j - 1), U (i + 1) (j - 1), y, U (i + 1) j) +
      Ld₁ (U (i - 1) (j - 1), U i (j - 1), U (i - 1) j, y)) (U i j) := by fun_prop
  have hd₂ : DifferentiableAt ℝ (fun y : E ↦
      Ld₂ (y, U (i + 1) j, U i (j + 1), U (i + 1) (j + 1)) +
      Ld₂ (U (i - 1) j, y, U (i - 1) (j + 1), U i (j + 1)) +
      Ld₂ (U i (j - 1), U (i + 1) (j - 1), y, U (i + 1) j) +
      Ld₂ (U (i - 1) (j - 1), U i (j - 1), U (i - 1) j, y)) (U i j) := by fun_prop
  rw [← (hd₁.hasFDerivAt.fun_add hd₂.hasFDerivAt).fderiv]
  exact congrArg (fun f ↦ fderiv ℝ f (U i j)) (funext fun _ ↦ by ring)

private lemma del4ptStencil_neg {Ld : E × E × E × E → ℝ} (hLd : Differentiable ℝ Ld)
    (U : ℤ → ℤ → E) (i j : ℤ) :
    del4ptStencil (-Ld) U i j = -del4ptStencil Ld U i j := by
  rw [del4ptStencil_def, del4ptStencil_def]
  have hd : DifferentiableAt ℝ (fun y : E ↦
      Ld (y, U (i + 1) j, U i (j + 1), U (i + 1) (j + 1)) +
      Ld (U (i - 1) j, y, U (i - 1) (j + 1), U i (j + 1)) +
      Ld (U i (j - 1), U (i + 1) (j - 1), y, U (i + 1) j) +
      Ld (U (i - 1) (j - 1), U i (j - 1), U (i - 1) j, y)) (U i j) := by fun_prop
  rw [← hd.hasFDerivAt.fun_neg.fderiv]
  exact congrArg (fun f ↦ fderiv ℝ f (U i j)) (funext fun _ ↦ by simp only [Pi.neg_apply]; ring)

private lemma hasFDerivAt_fst_const {G : E × E → ℝ} (hG : Differentiable ℝ G) (x₀ c : E) :
    HasFDerivAt (fun y : E ↦ G (y, c))
      ((fderiv ℝ G (x₀, c)).comp ((ContinuousLinearMap.id ℝ E).prod 0)) x₀ :=
  (hG (x₀, c)).hasFDerivAt.comp x₀
    ((hasFDerivAt_id (𝕜 := ℝ) x₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) c x₀))

private lemma hasFDerivAt_const_snd {G : E × E → ℝ} (hG : Differentiable ℝ G) (c x₀ : E) :
    HasFDerivAt (fun y : E ↦ G (c, y))
      ((fderiv ℝ G (c, x₀)).comp (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ E))) x₀ :=
  (hG (c, x₀)).hasFDerivAt.comp x₀
    ((hasFDerivAt_const (𝕜 := ℝ) c x₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) x₀))

/-- The 9-point discrete Euler--Lagrange stencil identically annihilates every 4-point discrete
divergence `discreteGauge4pt φ₁ φ₂` for differentiable edge fluxes `φ₁, φ₂ : E × E → ℝ`. -/
theorem del4ptStencil_discreteGauge4pt_eq_zero {φ₁ φ₂ : E × E → ℝ}
    (hφ₁ : Differentiable ℝ φ₁) (hφ₂ : Differentiable ℝ φ₂) (U : ℤ → ℤ → E) (i j : ℤ) :
    del4ptStencil (discreteGauge4pt φ₁ φ₂) U i j = 0 := by
  rw [del4ptStencil_def]
  have h1T := hasFDerivAt_fst_const hφ₁ (U i j) (U i (j + 1))
  have h1B := hasFDerivAt_const_snd hφ₁ (U i (j - 1)) (U i j)
  have h2R := hasFDerivAt_fst_const hφ₂ (U i j) (U (i + 1) j)
  have h2L := hasFDerivAt_const_snd hφ₂ (U (i - 1) j) (U i j)
  let c₀ : ℝ := (-φ₁ (U (i + 1) j, U (i + 1) (j + 1)) - φ₂ (U i (j + 1), U (i + 1) (j + 1))) +
    (φ₁ (U (i - 1) j, U (i - 1) (j + 1)) - φ₂ (U (i - 1) (j + 1), U i (j + 1))) +
    (-φ₁ (U (i + 1) (j - 1), U (i + 1) j) + φ₂ (U i (j - 1), U (i + 1) (j - 1))) +
    (φ₁ (U (i - 1) (j - 1), U (i - 1) j) + φ₂ (U (i - 1) (j - 1), U i (j - 1)))
  have hsum := ((((h1T.fun_add h2R).fun_add (h1T.fun_neg.fun_add h2L)).fun_add
    (h1B.fun_sub h2R)).fun_add (h1B.fun_neg.fun_sub h2L)).add_const c₀
  rw [show (fun y : E ↦ ((((φ₁ (y, U i (j + 1)) + φ₂ (y, U (i + 1) j)) +
      (-φ₁ (y, U i (j + 1)) + φ₂ (U (i - 1) j, y))) +
      (φ₁ (U i (j - 1), y) - φ₂ (y, U (i + 1) j))) +
      (-φ₁ (U i (j - 1), y) - φ₂ (U (i - 1) j, y))) + c₀) =
      fun y ↦ discreteGauge4pt φ₁ φ₂ (y, U (i + 1) j, U i (j + 1), U (i + 1) (j + 1)) +
        discreteGauge4pt φ₁ φ₂ (U (i - 1) j, y, U (i - 1) (j + 1), U i (j + 1)) +
        discreteGauge4pt φ₁ φ₂ (U i (j - 1), U (i + 1) (j - 1), y, U (i + 1) j) +
        discreteGauge4pt φ₁ φ₂ (U (i - 1) (j - 1), U i (j - 1), U (i - 1) j, y) from
      funext fun y ↦ by dsimp only [c₀]; simp only [discreteGauge4pt_def]; ring] at hsum
  rw [hsum.fderiv]; ext v; simp only [add_apply, sub_apply, neg_apply, zero_apply]; ring

/-- Adding `discreteGauge4pt φ₁ φ₂` to a differentiable 4-point discrete Lagrangian `Ld` leaves
`del4ptStencil` unchanged. -/
theorem del4ptStencil_add_discreteGauge4pt {Ld : E × E × E × E → ℝ} {φ₁ φ₂ : E × E → ℝ}
    (hLd : Differentiable ℝ Ld) (hφ₁ : Differentiable ℝ φ₁) (hφ₂ : Differentiable ℝ φ₂)
    (U : ℤ → ℤ → E) (i j : ℤ) :
    del4ptStencil (fun p ↦ Ld p + discreteGauge4pt φ₁ φ₂ p) U i j = del4ptStencil Ld U i j := by
  rw [del4ptStencil_add hLd (differentiable_discreteGauge4pt hφ₁ hφ₂),
    del4ptStencil_discreteGauge4pt_eq_zero hφ₁ hφ₂, add_zero]

/-- Two differentiable 4-point discrete Lagrangians `Ld₁` and `Ld₂` whose difference equals
`discreteGauge4pt φ₁ φ₂` (for differentiable `φ₁, φ₂`) yield identical 9-point discrete
Euler--Lagrange equations everywhere on the lattice. -/
theorem del4ptStencil_eq_of_sub_eq_discreteGauge4pt
    {Ld₁ Ld₂ : E × E × E × E → ℝ} {φ₁ φ₂ : E × E → ℝ}
    (hLd₁ : Differentiable ℝ Ld₁) (hLd₂ : Differentiable ℝ Ld₂)
    (hφ₁ : Differentiable ℝ φ₁) (hφ₂ : Differentiable ℝ φ₂)
    (hsub : ∀ p : E × E × E × E, Ld₁ p - Ld₂ p = discreteGauge4pt φ₁ φ₂ p)
    (U : ℤ → ℤ → E) (i j : ℤ) :
    del4ptStencil Ld₁ U i j = del4ptStencil Ld₂ U i j := by
  have h0 : del4ptStencil (fun p ↦ Ld₁ p + (-Ld₂) p) U i j = 0 := by
    rw [show (fun p ↦ Ld₁ p + (-Ld₂) p) = discreteGauge4pt φ₁ φ₂ from
        funext fun p ↦ by rw [Pi.neg_apply, ← sub_eq_add_neg, hsub p],
      del4ptStencil_discreteGauge4pt_eq_zero hφ₁ hφ₂]
  rw [del4ptStencil_add hLd₁ hLd₂.neg, del4ptStencil_neg hLd₂, add_neg_eq_zero] at h0
  exact h0

end DiscreteGaugeFreedom

/-! ### 3. Discrete Wave Gauge Invariance -/

section DiscreteWaveGauge

/-- Gauge invariance of the 3-point discrete wave stencil `discreteWaveLd Δt Δx V` under adding
`discreteGauge3pt χ₁ χ₂ χ₃`. -/
theorem del3ptStencil_discreteWaveLd_add_gauge (Δt Δx : ℝ) {V χ₁ χ₂ χ₃ : ℝ → ℝ}
    (hV : Differentiable ℝ V) (hχ₁ : Differentiable ℝ χ₁) (hχ₂ : Differentiable ℝ χ₂)
    (hχ₃ : Differentiable ℝ χ₃) (U : ℤ → ℤ → ℝ) (i j : ℤ) :
    del3ptStencil (fun p ↦ discreteWaveLd Δt Δx V p + discreteGauge3pt χ₁ χ₂ χ₃ p) U i j =
      del3ptStencil (discreteWaveLd Δt Δx V) U i j := by
  refine del3ptStencil_add_discreteGauge3pt ?_ hχ₁ hχ₂ hχ₃ U i j
  rw [show discreteWaveLd Δt Δx V = fun z : ℝ × ℝ × ℝ ↦
      (1 / 2 : ℝ) * (((z.2.1 - z.1) * Δt⁻¹) * ((z.2.1 - z.1) * Δt⁻¹)) -
        (1 / 2 : ℝ) * (((z.2.2 - z.1) * Δx⁻¹) * ((z.2.2 - z.1) * Δx⁻¹)) - V z.1 from
      funext fun z ↦ by rw [discreteWaveLd_def]; ring]
  fun_prop

end DiscreteWaveGauge

end Papers.arxiv_2308_05082
