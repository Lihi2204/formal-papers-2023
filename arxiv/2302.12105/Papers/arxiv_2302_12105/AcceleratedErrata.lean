module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Scagliotti, Piero Colli
   Franzone, "A subgradient method with constant step-size for $\ell_1$-composite optimization",
   arXiv:2302.12105, https://arxiv.org/abs/2302.12105v2, DOI:
   https://doi.org/10.1007/s40574-023-00389-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12105.AcceleratedMethod

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Source Discrepancy Counterexamples for the Accelerated Subgradient Method

This module formalizes concrete two-dimensional smooth strongly convex quadratic counterexamples
(`errataSmooth1`, `errataSmooth2`) demonstrating how the two literal typographical formulas in
Section 3 of `arXiv:2302.12105v2` (`sub_arxiv_2.tex`) fail if
left unrepaired:

1. **Directional derivative sign on negative coordinates (`sub_arxiv_2.tex:837`,
   )**: The second clause of  prints
   `∂_i g(q') + γ` for `(q_i < 0) ∨ (q'_i < 0)`, repeating `+ γ` instead of `- γ`. The proof of
    (`sub_arxiv_2.tex:889–891`) defines
   `\tilde f(z) = g(z) + γ ∑_{i ∈ ξ^+} z_i - γ ∑_{i ∈ ξ^-} z_i` and uses
   `∇\tilde f(q') = \widetilde ∂ f(q')`, requiring `∂_i g(q') - γ` on `ξ^-`. With the literal `+ γ`
   formula (`accDirDerivLiteral`), `errata_literal_dirDeriv_counterexample` shows that on
   `errataSmooth1` (`γ = 10`, `μ = 1`, `L = 4`, `h = 1 / 4`, `x₀ = ![-7 / 4, 0]`), iteration
   `k = 3` of `accIterLiteralDirDeriv` fails to restart and produces an output strictly worse than
   `subgradStep`.
2. **Sign-change index set in the momentum phase (`sub_arxiv_2.tex:813`,
    line 27)**: Inside `if ∃ i : sign(q'_i · q_i) < 0` (line 26), line
   27 writes `J ← { i | sign(q'_i · x_i) < 0 }` with `x_i` instead of `q_i`, whereas the
   well-definedness remark (`sub_arxiv_2.tex:841`) and the proof of
   (`sub_arxiv_2.tex:870`) rely on lines 26–30 enforcing `sign(q_i · q'_i) ≥ 0` for all `i`. On
   `errataSmooth2` (`γ = 50`, `μ = 1`, `L = 9`, `h = 1 / 9`), both
   `errata_literal_line27_counterexample` (`x_i = x_i^k`, from `x₀ = ![1, 2]` at `k = 1`) and
   `errata_literal_line27_init_counterexample` (`x_i = x_i^0`, from `x₀ = ![-1, -30]` at `k = 2`)
   yield `sign(q_0 · q'_0) = -1 < 0`, so the first two clauses of
   overlap with distinct values `∂_0 g(q') + 50 ≠ ∂_0 g(q') - 50`.

## Main declarations

- **Literal discrepancy models & counterexamples**:
  `Papers.arxiv_2302_12105.accDirDerivLiteral`, `accDirDerivLiteral_apply`,
  `accStepLiteralDirDeriv`, `accIterLiteralDirDeriv`, `accIterLiteralDirDeriv_zero`,
  `accIterLiteralDirDeriv_succ`, `errataSmooth1`, `errataSmooth1_def`, `errataSmooth1_apply`,
  `errata_literal_dirDeriv_counterexample`, `accMomPhaseLiteralJ`, `accStepLiteralMomCurr`,
  `accIterLiteralMomCurr`, `accStepLiteralMomInit`, `accIterLiteralMomInit`, `errataSmooth2`,
  `errataSmooth2_def`, `errataSmooth2_apply`, `errata_literal_line27_counterexample`,
  `errata_literal_line27_init_counterexample`.
-/

public section

namespace Papers.arxiv_2302_12105

open Filter Set
open scoped InnerProductSpace

/-! ### Literal source discrepancies and concrete 2D counterexample witnesses -/

section ErrataCounterexamples

variable {n : ℕ}

/-- Literal printed directional-derivative formula with `+ γ` on both `(0 < q i ∨ 0 < q' i)` and
`(q i < 0 ∨ q' i < 0)`. -/
@[expose] noncomputable def accDirDerivLiteral (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (q q' : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact WithLp.toLp 2 fun i ↦
    if 0 < q i ∨ 0 < q' i then gradient g q' i + γ
    else if q i < 0 ∨ q' i < 0 then gradient g q' i + γ
    else gradient g q' i

@[simp, grind =]
theorem accDirDerivLiteral_apply (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (q q' : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    accDirDerivLiteral g γ q q' i =
      if 0 < q i ∨ 0 < q' i then gradient g q' i + γ
      else if q i < 0 ∨ q' i < 0 then gradient g q' i + γ
      else gradient g q' i := by
  unfold accDirDerivLiteral; simp

/-- Single step of the accelerated method using `accDirDerivLiteral` in the restart condition. -/
@[expose] noncomputable def accStepLiteralDirDeriv (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ h : ℝ)
    (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := by
  classical
  let sub := accSubphase (l1Composite g γ) h state.1 state.2
  let mom := accMomPhase h sub.2.1 sub.2.2
  exact if ⟪accDirDerivLiteral g γ sub.2.1 mom.1, mom.2⟫_ℝ ≤ 0 then
    (mom.1, mom.2 + (Real.sqrt h)⁻¹ • (sub.2.1 - sub.1))
  else (sub.2.1, (Real.sqrt h)⁻¹ • (sub.2.1 - sub.1))

/-- Trajectory of `accStepLiteralDirDeriv` starting from `(x₀, 0)`. -/
@[expose] noncomputable def accIterLiteralDirDeriv (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (x₀, 0)
  | k + 1 => accStepLiteralDirDeriv g γ h (accIterLiteralDirDeriv g γ h x₀ k)

@[simp, grind =]
theorem accIterLiteralDirDeriv_zero (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : accIterLiteralDirDeriv g γ h x₀ 0 = (x₀, 0) := rfl

@[simp, grind =]
theorem accIterLiteralDirDeriv_succ (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    accIterLiteralDirDeriv g γ h x₀ (k + 1) =
      accStepLiteralDirDeriv g γ h (accIterLiteralDirDeriv g γ h x₀ k) := rfl

/-- Literal momentum phase testing `Real.sign (qRaw i * q i) < 0` in the outer conditional and
defining `J` via `Real.sign (qRaw i * xRef i) < 0` against a reference vector `xRef`. -/
@[expose] noncomputable def accMomPhaseLiteralJ (h : ℝ) (xRef q pMid : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := by
  classical
  let qRaw : EuclideanSpace ℝ (Fin n) := q + Real.sqrt h • pMid
  exact if ∃ i : Fin n, Real.sign (qRaw i * q i) < 0 then
    let q' : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i ↦ if Real.sign (qRaw i * xRef i) < 0 then 0 else qRaw i
    (q', (Real.sqrt h)⁻¹ • (q' - q))
  else (qRaw, pMid)

/-- Single step of the accelerated method using `accMomPhaseLiteralJ` with `xRef = state.1`. -/
@[expose] noncomputable def accStepLiteralMomCurr (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ h : ℝ)
    (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := by
  classical
  let sub := accSubphase (l1Composite g γ) h state.1 state.2
  let mom := accMomPhaseLiteralJ h state.1 sub.2.1 sub.2.2
  exact if ⟪accDirDeriv g γ sub.2.1 mom.1, mom.2⟫_ℝ ≤ 0 then
    (mom.1, mom.2 + (Real.sqrt h)⁻¹ • (sub.2.1 - sub.1))
  else (sub.2.1, (Real.sqrt h)⁻¹ • (sub.2.1 - sub.1))

/-- Trajectory of `accStepLiteralMomCurr` starting from `(x₀, 0)`. -/
@[expose] noncomputable def accIterLiteralMomCurr (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (x₀, 0)
  | k + 1 => accStepLiteralMomCurr g γ h (accIterLiteralMomCurr g γ h x₀ k)

/-- Single step of the accelerated method using `accMomPhaseLiteralJ` with `xRef = x₀`. -/
@[expose] noncomputable def accStepLiteralMomInit (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := by
  classical
  let sub := accSubphase (l1Composite g γ) h state.1 state.2
  let mom := accMomPhaseLiteralJ h x₀ sub.2.1 sub.2.2
  exact if ⟪accDirDeriv g γ sub.2.1 mom.1, mom.2⟫_ℝ ≤ 0 then
    (mom.1, mom.2 + (Real.sqrt h)⁻¹ • (sub.2.1 - sub.1))
  else (sub.2.1, (Real.sqrt h)⁻¹ • (sub.2.1 - sub.1))

/-- Trajectory of `accStepLiteralMomInit` starting from `(x₀, 0)`. -/
@[expose] noncomputable def accIterLiteralMomInit (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (x₀, 0)
  | k + 1 => accStepLiteralMomInit g γ h x₀ (accIterLiteralMomInit g γ h x₀ k)

/-- Smooth strongly convex 2D quadratic objective
`errataSmooth1 x = 1 / 2 * (x 0 + 12) ^ 2 + 2 * (x 1) ^ 2` (`μ = 1`, `L = 4`). -/
@[expose] noncomputable def errataSmooth1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / 2 * (x 0 + 12) ^ 2 + 2 * (x 1) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2302_12105.errataSmooth1`. -/
theorem errataSmooth1_def (x : EuclideanSpace ℝ (Fin 2)) :
    errataSmooth1 x = 1 / 2 * (x 0 + 12) ^ 2 + 2 * (x 1) ^ 2 := rfl

@[simp, grind =]
theorem errataSmooth1_apply (x : EuclideanSpace ℝ (Fin 2)) :
    errataSmooth1 x = 1 / 2 * (x 0 + 12) ^ 2 + 2 * (x 1) ^ 2 := rfl

/-- Coupled smooth strongly convex 2D quadratic objective
`errataSmooth2 x = 5 / 2 * (x 0) ^ 2 + 4 * x 0 * x 1 + 5 / 2 * (x 1) ^ 2 - 54 * x 0 - 46 * x 1`
(`μ = 1`, `L = 9`). -/
@[expose] noncomputable def errataSmooth2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  5 / 2 * (x 0) ^ 2 + 4 * x 0 * x 1 + 5 / 2 * (x 1) ^ 2 - 54 * x 0 - 46 * x 1

/-- Definitional unfolding of `Papers.arxiv_2302_12105.errataSmooth2`. -/
theorem errataSmooth2_def (x : EuclideanSpace ℝ (Fin 2)) :
    errataSmooth2 x =
      5 / 2 * (x 0) ^ 2 + 4 * x 0 * x 1 + 5 / 2 * (x 1) ^ 2 - 54 * x 0 - 46 * x 1 := rfl

@[simp, grind =]
theorem errataSmooth2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    errataSmooth2 x =
      5 / 2 * (x 0) ^ 2 + 4 * x 0 * x 1 + 5 / 2 * (x 1) ^ 2 - 54 * x 0 - 46 * x 1 := rfl

private noncomputable def errataQuad2d (a b c d e k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a * (x 0) ^ 2 + b * x 0 * x 1 + c * (x 1) ^ 2 + d * x 0 + e * x 1 + k

private lemma errataFin2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma errataFin2_ext {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma errataSqrt_one_div_four : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma errataSqrt_one_div_nine : Real.sqrt (1 / 9 : ℝ) = 1 / 3 := by
  rw [show (1 / 9 : ℝ) = (1 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma errataQuad2d_contDiff (a b c d e k : ℝ) :
    ContDiff ℝ 1 (errataQuad2d a b c d e k) := by
  have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (((((contDiff_const.mul (hp0.pow 2)).add ((contDiff_const.mul hp0).mul hp1)).add
    (contDiff_const.mul (hp1.pow 2))).add (contDiff_const.mul hp0)).add
    (contDiff_const.mul hp1)).add contDiff_const

private lemma errataDeriv_quad_zero (A B C : ℝ) :
    deriv (fun t : ℝ ↦ A * t ^ 2 + B * t + C) 0 = B := by
  have hd : HasDerivAt (fun t : ℝ ↦ A * t ^ 2 + B * t + C)
      (A * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) + B * 1) 0 := by
    have hfun : (fun t : ℝ ↦ A * t ^ 2 + B * t + C) =
        fun x : ℝ ↦ ((fun y : ℝ ↦ A * y ^ 2) + (fun y : ℝ ↦ B * id y)) x + C := by
      ext t; simp
    rw [hfun]
    exact (((hasDerivAt_pow 2 (0 : ℝ)).const_mul A).add
      ((hasDerivAt_id (0 : ℝ)).const_mul B)).add_const C
  rw [hd.deriv]; ring

private lemma errataQuad2d_gradient (a b c d e k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (errataQuad2d a b c d e k) x =
      WithLp.toLp 2 ![2 * a * x 0 + b * x 1 + d, b * x 0 + 2 * c * x 1 + e] := by
  have hdiff := (errataQuad2d_contDiff a b c d e k).differentiable_one
  refine errataFin2_ext ?_ ?_
  · rw [gradient_apply_eq_deriv_single (hdiff x) 0]
    have hfun : (fun t : ℝ ↦ errataQuad2d a b c d e k (x + t • EuclideanSpace.single 0 1)) =
        fun t ↦ a * t ^ 2 + (2 * a * x 0 + b * x 1 + d) * t + errataQuad2d a b c d e k x := by
      ext t; simp [errataQuad2d]; ring
    rw [hfun, errataDeriv_quad_zero]; rfl
  · rw [gradient_apply_eq_deriv_single (hdiff x) 1]
    have hfun : (fun t : ℝ ↦ errataQuad2d a b c d e k (x + t • EuclideanSpace.single 1 1)) =
        fun t ↦ c * t ^ 2 + (b * x 0 + 2 * c * x 1 + e) * t + errataQuad2d a b c d e k x := by
      ext t; simp [errataQuad2d]; ring
    rw [hfun, errataDeriv_quad_zero]; rfl

private lemma errataSmooth1_eq_quad2d : errataSmooth1 = errataQuad2d (1 / 2) 0 2 12 0 72 := by
  ext x; simp [errataSmooth1_apply, errataQuad2d]; ring

private lemma errataSmooth2_eq_quad2d :
    errataSmooth2 = errataQuad2d (5 / 2) 4 (5 / 2) (-54) (-46) 0 := by
  ext x; simp [errataSmooth2_apply, errataQuad2d]; ring

private lemma errataSmooth1_contDiff : ContDiff ℝ 1 errataSmooth1 :=
  errataSmooth1_eq_quad2d ▸ errataQuad2d_contDiff (1 / 2) 0 2 12 0 72

private lemma errataSmooth2_contDiff : ContDiff ℝ 1 errataSmooth2 :=
  errataSmooth2_eq_quad2d ▸ errataQuad2d_contDiff (5 / 2) 4 (5 / 2) (-54) (-46) 0

private lemma errataSmooth1_gradient (x : EuclideanSpace ℝ (Fin 2)) :
    gradient errataSmooth1 x = WithLp.toLp 2 ![x 0 + 12, 4 * x 1] := by
  rw [errataSmooth1_eq_quad2d, errataQuad2d_gradient]
  refine errataFin2_ext ?_ ?_ <;> (simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring)

private lemma errataSmooth2_gradient (x : EuclideanSpace ℝ (Fin 2)) :
    gradient errataSmooth2 x =
      WithLp.toLp 2 ![5 * x 0 + 4 * x 1 - 54, 4 * x 0 + 5 * x 1 - 46] := by
  rw [errataSmooth2_eq_quad2d, errataQuad2d_gradient]
  refine errataFin2_ext ?_ ?_ <;> (simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring)

private lemma errataSmooth1_strongConvexOn : StrongConvexOn Set.univ 1 errataSmooth1 := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [errataSmooth1_apply, errataFin2_norm_sq, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hdiff : a * (1 / 2 * (x 0 + 12) ^ 2 + 2 * x 1 ^ 2 - 1 / 2 * (x 0 ^ 2 + x 1 ^ 2)) +
      b * (1 / 2 * (y 0 + 12) ^ 2 + 2 * y 1 ^ 2 - 1 / 2 * (y 0 ^ 2 + y 1 ^ 2)) -
      (1 / 2 * (a * x 0 + b * y 0 + 12) ^ 2 + 2 * (a * x 1 + b * y 1) ^ 2 -
        1 / 2 * ((a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2)) =
      3 / 2 * a * b * (x 1 - y 1) ^ 2 := by
    rw [show a = 1 - b by linarith]; ring
  linarith [show 0 ≤ 3 / 2 * a * b * (x 1 - y 1) ^ 2 by positivity]

private lemma errataSmooth2_strongConvexOn : StrongConvexOn Set.univ 1 errataSmooth2 := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [errataSmooth2_apply, errataFin2_norm_sq, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hdiff :
      a * (5 / 2 * x 0 ^ 2 + 4 * x 0 * x 1 + 5 / 2 * x 1 ^ 2 - 54 * x 0 - 46 * x 1 -
          1 / 2 * (x 0 ^ 2 + x 1 ^ 2)) +
        b * (5 / 2 * y 0 ^ 2 + 4 * y 0 * y 1 + 5 / 2 * y 1 ^ 2 - 54 * y 0 - 46 * y 1 -
          1 / 2 * (y 0 ^ 2 + y 1 ^ 2)) -
        (5 / 2 * (a * x 0 + b * y 0) ^ 2 + 4 * (a * x 0 + b * y 0) * (a * x 1 + b * y 1) +
          5 / 2 * (a * x 1 + b * y 1) ^ 2 - 54 * (a * x 0 + b * y 0) - 46 * (a * x 1 + b * y 1) -
          1 / 2 * ((a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2)) =
      2 * a * b * ((x 0 + x 1) - (y 0 + y 1)) ^ 2 := by
    rw [show a = 1 - b by linarith]; ring
  linarith [show 0 ≤ 2 * a * b * ((x 0 + x 1) - (y 0 + y 1)) ^ 2 by positivity]

private lemma errataSmooth1_lipschitzWith_gradient :
    LipschitzWith (4 : ℝ).toNNReal (gradient errataSmooth1) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  rw [Real.coe_toNNReal 4 (by norm_num), dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, errataFin2_norm_sq, errataFin2_norm_sq, errataSmooth1_gradient,
    errataSmooth1_gradient]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

private lemma errataSmooth2_lipschitzWith_gradient :
    LipschitzWith (9 : ℝ).toNNReal (gradient errataSmooth2) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  rw [Real.coe_toNNReal 9 (by norm_num), dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, errataFin2_norm_sq, errataFin2_norm_sq, errataSmooth2_gradient,
    errataSmooth2_gradient]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg ((x 0 - y 0) - (x 1 - y 1))]

private lemma errataSmooth1_subphase_neg {c p0 : ℝ} (hc : c < 0) (hq : 3 / 4 * c - 1 / 2 < 0) :
    accSubphase (l1Composite errataSmooth1 10) (1 / 4)
        (WithLp.toLp 2 ![c, 0]) (WithLp.toLp 2 ![p0, 0]) =
      (WithLp.toLp 2 ![c, 0], WithLp.toLp 2 ![3 / 4 * c - 1 / 2, 0],
        WithLp.toLp 2 ![p0, 0]) := by
  have hg_conv : ConvexOn ℝ Set.univ errataSmooth1 :=
    strongConvexOn_zero.mp (errataSmooth1_strongConvexOn.mono (by norm_num))
  have hg_diff := errataSmooth1_contDiff.differentiable_one
  set x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c, 0]
  have htemp : subgradTemp (l1Composite errataSmooth1 10) (1 / 4) x =
      WithLp.toLp 2 ![3 / 4 * c - 1 / 2, 0] := by
    refine errataFin2_ext ?_ ?_
    · rw [subgradTemp_apply, minNormSubgrad_l1Composite_of_ne_zero hg_conv hg_diff (by norm_num)
        (show x 0 ≠ 0 by simpa [x] using hc.ne), errataSmooth1_gradient]
      simp only [x, Matrix.cons_val_zero]; rw [Real.sign_of_neg hc]; ring
    · rw [subgradTemp_apply, minNormSubgrad_l1Composite_of_eq_zero hg_conv hg_diff (by norm_num)
        (by simp [x]), errataSmooth1_gradient]
      simp [x]
  have hsign : ∀ i : Fin 2,
      0 ≤ Real.sign (subgradTemp (l1Composite errataSmooth1 10) (1 / 4) x i * x i) := by
    intro i; fin_cases i
    · rw [htemp]; change 0 ≤ Real.sign ((3 / 4 * c - 1 / 2) * c)
      rw [Real.sign_of_pos (mul_pos_of_neg_of_neg hq hc)]; norm_num
    · rw [htemp]; simp [x]
  rw [accSubphase_of_forall_sign_nonneg hsign, htemp]
  refine Prod.ext rfl (Prod.ext rfl (errataFin2_ext ?_ (by simp)))
  simp only [Matrix.cons_val_zero]; exact ite_eq_right hq.ne

private lemma errataSmooth1_step_literal_neg {c p0 : ℝ}
    (hc : c < 0) (hq : 3 / 4 * c - 1 / 2 < 0)
    (hqp : 3 / 4 * c - 1 / 2 + 1 / 2 * p0 < 0)
    (hr : (3 / 4 * c - 1 / 2 + 1 / 2 * p0 + 22) * p0 ≤ 0) :
    accStepLiteralDirDeriv errataSmooth1 10 (1 / 4)
        (WithLp.toLp 2 ![c, 0], WithLp.toLp 2 ![p0, 0]) =
      (WithLp.toLp 2 ![3 / 4 * c - 1 / 2 + 1 / 2 * p0, 0],
        WithLp.toLp 2 ![p0 + 2 * (-1 / 4 * c - 1 / 2), 0]) := by
  set q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4 * c - 1 / 2, 0]
  set pVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p0, 0]
  set q' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4 * c - 1 / 2 + 1 / 2 * p0, 0]
  have hraw : q + Real.sqrt (1 / 4 : ℝ) • pVec = q' := by
    rw [errataSqrt_one_div_four]
    exact errataFin2_ext (by simp [q, pVec, q']) (by simp [q, pVec, q'])
  have hmom_sign : ∀ i : Fin 2, 0 ≤ Real.sign ((q + Real.sqrt (1 / 4 : ℝ) • pVec) i * q i) := by
    intro i; rw [hraw]; fin_cases i
    · change 0 ≤ Real.sign ((3 / 4 * c - 1 / 2 + 1 / 2 * p0) * (3 / 4 * c - 1 / 2))
      rw [Real.sign_of_pos (mul_pos_of_neg_of_neg hqp hq)]; norm_num
    · simp [q, q']
  have hmom : accMomPhase (1 / 4) q pVec = (q', pVec) := by
    rw [accMomPhase_of_forall_sign_nonneg hmom_sign, hraw]
  have hinner : ⟪accDirDerivLiteral errataSmooth1 10 q q', pVec⟫_ℝ =
      (3 / 4 * c - 1 / 2 + 1 / 2 * p0 + 22) * p0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    have h0 : accDirDerivLiteral errataSmooth1 10 q q' 0 =
        3 / 4 * c - 1 / 2 + 1 / 2 * p0 + 22 := by
      have hnpos : ¬ (0 < q 0 ∨ 0 < q' 0) := by
        simp only [q, q', Matrix.cons_val_zero]; push Not; exact ⟨hq.le, hqp.le⟩
      have hneg : q 0 < 0 ∨ q' 0 < 0 := Or.inl (by simpa [q] using hq)
      rw [accDirDerivLiteral_apply, ite_eq_right hnpos, ite_eq_left hneg, errataSmooth1_gradient]
      simp only [q', Matrix.cons_val_zero]; ring
    simp only [RCLike.inner_apply, conj_trivial, pVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, add_zero]
    rw [h0]; ring
  unfold accStepLiteralDirDeriv; dsimp only
  rw [errataSmooth1_subphase_neg hc hq]; dsimp only
  rw [hmom]; dsimp only
  rw [hinner, ite_eq_left hr, errataSqrt_one_div_four]
  refine Prod.ext rfl (errataFin2_ext ?_ (by simp [pVec]))
  simp only [pVec, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.cons_val_zero]
  change p0 + (1 / 2 : ℝ)⁻¹ * (3 / 4 * c - 1 / 2 - c) = p0 + 2 * (-1 / 4 * c - 1 / 2); ring

/-- Counterexample for the literal `+ γ` directional derivative on negative coordinates:
`errataSmooth1` satisfies all standing assumptions (`0 < 10`, `0 < 1 < 4`, $C^1$ regularity,
`1`-strong convexity, `4`-Lipschitz gradient), yet at step size `h = 1 / 4` starting from
`x₀ = ![-7 / 4, 0]` with zero initial momentum, state `s₃` at iteration `k = 3` of
`accIterLiteralDirDeriv` satisfies
`l1Composite errataSmooth1 10 (subgradStep (l1Composite errataSmooth1 10) (1 / 4) s₃.1) <
l1Composite errataSmooth1 10 (accStepLiteralDirDeriv errataSmooth1 10 (1 / 4) s₃).1`. -/
theorem errata_literal_dirDeriv_counterexample :
    (0 : ℝ) < 10 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < 4 ∧
      ContDiff ℝ 1 errataSmooth1 ∧
      StrongConvexOn Set.univ 1 errataSmooth1 ∧
      LipschitzWith (4 : ℝ).toNNReal (gradient errataSmooth1) ∧
      let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-7 / 4 : ℝ), 0]
      let s₃ := accIterLiteralDirDeriv errataSmooth1 10 (1 / 4) x₀ 3
      l1Composite errataSmooth1 10
          (subgradStep (l1Composite errataSmooth1 10) (1 / 4) s₃.1) <
        l1Composite errataSmooth1 10
          (accStepLiteralDirDeriv errataSmooth1 10 (1 / 4) s₃).1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, errataSmooth1_contDiff,
    errataSmooth1_strongConvexOn, errataSmooth1_lipschitzWith_gradient, ?_⟩
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-7 / 4 : ℝ), 0]
  have hz0 : (0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![(0 : ℝ), 0] :=
    errataFin2_ext (by simp) (by simp)
  have hs1 : accIterLiteralDirDeriv errataSmooth1 10 (1 / 4) x₀ 1 =
      (WithLp.toLp 2 ![(-29 / 16 : ℝ), 0], WithLp.toLp 2 ![(-1 / 8 : ℝ), 0]) := by
    rw [accIterLiteralDirDeriv_succ, accIterLiteralDirDeriv_zero, hz0,
      errataSmooth1_step_literal_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact Prod.ext (errataFin2_ext (by norm_num) (by norm_num))
      (errataFin2_ext (by norm_num) (by norm_num))
  have hs2 : accIterLiteralDirDeriv errataSmooth1 10 (1 / 4) x₀ 2 =
      (WithLp.toLp 2 ![(-123 / 64 : ℝ), 0], WithLp.toLp 2 ![(-7 / 32 : ℝ), 0]) := by
    rw [accIterLiteralDirDeriv_succ, hs1,
      errataSmooth1_step_literal_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact Prod.ext (errataFin2_ext (by norm_num) (by norm_num))
      (errataFin2_ext (by norm_num) (by norm_num))
  have hs3 : accIterLiteralDirDeriv errataSmooth1 10 (1 / 4) x₀ 3 =
      (WithLp.toLp 2 ![(-525 / 256 : ℝ), 0], WithLp.toLp 2 ![(-33 / 128 : ℝ), 0]) := by
    rw [accIterLiteralDirDeriv_succ, hs2,
      errataSmooth1_step_literal_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact Prod.ext (errataFin2_ext (by norm_num) (by norm_num))
      (errataFin2_ext (by norm_num) (by norm_num))
  dsimp only; rw [hs3]
  have hs4 : (accStepLiteralDirDeriv errataSmooth1 10 (1 / 4)
        (WithLp.toLp 2 ![(-525 / 256 : ℝ), 0], WithLp.toLp 2 ![(-33 / 128 : ℝ), 0])).1 =
      WithLp.toLp 2 ![(-2219 / 1024 : ℝ), 0] := by
    rw [errataSmooth1_step_literal_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact errataFin2_ext (by norm_num) (by norm_num)
  have hsubg : subgradStep (l1Composite errataSmooth1 10) (1 / 4)
        (WithLp.toLp 2 ![(-525 / 256 : ℝ), 0]) =
      WithLp.toLp 2 ![(-2087 / 1024 : ℝ), 0] := by
    rw [← accSubphase_q_eq_subgradStep (l1Composite errataSmooth1 10) (1 / 4)
      (WithLp.toLp 2 ![(-525 / 256 : ℝ), 0]) (WithLp.toLp 2 ![(0 : ℝ), 0]),
      errataSmooth1_subphase_neg (by norm_num) (by norm_num)]
    exact errataFin2_ext (by norm_num) (by norm_num)
  rw [hs4, hsubg, l1Composite_apply, l1Composite_apply, errataSmooth1_apply, errataSmooth1_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

private noncomputable def errataCoordSub50 (xi gi : ℝ) : ℝ :=
  if 0 < xi then gi + 50
  else if xi < 0 then gi - 50
  else if gi < -50 then gi + 50
  else if 50 < gi then gi - 50
  else 0

private lemma errataSmooth2_minNormSubgrad_eq (x0 x1 : ℝ) :
    minNormSubgrad (l1Composite errataSmooth2 50) (WithLp.toLp 2 ![x0, x1]) =
      WithLp.toLp 2 ![errataCoordSub50 x0 (5 * x0 + 4 * x1 - 54),
        errataCoordSub50 x1 (4 * x0 + 5 * x1 - 46)] := by
  have hg_conv : ConvexOn ℝ Set.univ errataSmooth2 :=
    strongConvexOn_zero.mp (errataSmooth2_strongConvexOn.mono (by norm_num))
  have hg_diff := errataSmooth2_contDiff.differentiable_one
  have hcoord : ∀ (xi gi : ℝ),
      (if xi ≠ 0 then gi + 50 * Real.sign xi else Real.sign gi * max (|gi| - 50) 0) =
        errataCoordSub50 xi gi := fun xi gi ↦ by
    unfold errataCoordSub50
    rcases lt_trichotomy xi 0 with hxn | rfl | hxp
    · rw [ite_eq_left hxn.ne, Real.sign_of_neg hxn, ite_eq_right (not_lt.mpr hxn.le),
        ite_eq_left hxn]; ring
    · simp only [ne_eq, not_true_eq_false, ↓reduceIte, lt_self_iff_false]
      rcases lt_or_ge gi (-50) with hglt | hgge
      · have hgn : gi < 0 := by linarith
        rw [ite_eq_left hglt, Real.sign_of_neg hgn, abs_of_neg hgn,
          max_eq_left (by linarith)]; ring
      · rw [ite_eq_right (not_lt.mpr hgge)]
        rcases lt_or_ge 50 gi with hggt | hgle
        · have hgp : 0 < gi := by linarith
          rw [ite_eq_left hggt, Real.sign_of_pos hgp, abs_of_pos hgp,
            max_eq_left (by linarith)]; ring
        · have habs : |gi| ≤ 50 := abs_le.mpr ⟨hgge, hgle⟩
          rw [ite_eq_right (not_lt.mpr hgle), max_eq_right (by linarith), mul_zero]
    · rw [ite_eq_left hxp.ne', Real.sign_of_pos hxp, ite_eq_left hxp]; ring
  refine errataFin2_ext ?_ ?_
  · rw [minNormSubgrad_l1Composite_apply hg_conv hg_diff (by norm_num), errataSmooth2_gradient]
    change (if x0 ≠ 0 then 5 * x0 + 4 * x1 - 54 + 50 * Real.sign x0
      else Real.sign (5 * x0 + 4 * x1 - 54) * max (|5 * x0 + 4 * x1 - 54| - 50) 0) =
      errataCoordSub50 x0 (5 * x0 + 4 * x1 - 54)
    exact hcoord x0 (5 * x0 + 4 * x1 - 54)
  · rw [minNormSubgrad_l1Composite_apply hg_conv hg_diff (by norm_num), errataSmooth2_gradient]
    change (if x1 ≠ 0 then 4 * x0 + 5 * x1 - 46 + 50 * Real.sign x1
      else Real.sign (4 * x0 + 5 * x1 - 46) * max (|4 * x0 + 5 * x1 - 46| - 50) 0) =
      errataCoordSub50 x1 (4 * x0 + 5 * x1 - 46)
    exact hcoord x1 (4 * x0 + 5 * x1 - 46)

private lemma errataSmooth2_subgradTemp_eq (x0 x1 t0 t1 : ℝ)
    (h0 : x0 - 1 / 9 * errataCoordSub50 x0 (5 * x0 + 4 * x1 - 54) = t0)
    (h1 : x1 - 1 / 9 * errataCoordSub50 x1 (4 * x0 + 5 * x1 - 46) = t1) :
    subgradTemp (l1Composite errataSmooth2 50) (1 / 9) (WithLp.toLp 2 ![x0, x1]) =
      WithLp.toLp 2 ![t0, t1] := by
  refine errataFin2_ext ?_ ?_
  · rw [subgradTemp_apply, errataSmooth2_minNormSubgrad_eq]
    simpa only [Matrix.cons_val_zero] using h0
  · rw [subgradTemp_apply, errataSmooth2_minNormSubgrad_eq]
    change x1 - 1 / 9 * errataCoordSub50 x1 (4 * x0 + 5 * x1 - 46) = t1
    exact h1

/-- Counterexample for literal `J = { i | sign(q'_i · x_i) < 0 }` when `x_i` denotes the current
iterate `x_i^k`: `errataSmooth2` satisfies all standing assumptions (`0 < 50`, `0 < 1 < 9`, $C^1$
regularity, `1`-strong convexity, `9`-Lipschitz gradient), and at step size `h = 1 / 9` starting
from `x₀ = ![1, 2]` with zero momentum, iteration `k = 0` yields `(x₁, p₁) = (0, ![-3, -6])`, while
at iteration `k = 1` the subgradient subphase yields `q = ![4 / 9, 0]` and
`accMomPhaseLiteralJ (1 / 9) x₁ q pMid` yields `q'` with `q' 0 = -5 / 9`, violating
`0 ≤ Real.sign (q 0 * q' 0)` and making the positive and negative clauses overlap with distinct
values `gradient errataSmooth2 q' 0 + 50 ≠ gradient errataSmooth2 q' 0 - 50`. -/
theorem errata_literal_line27_counterexample :
    (0 : ℝ) < 50 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < 9 ∧
      ContDiff ℝ 1 errataSmooth2 ∧
      StrongConvexOn Set.univ 1 errataSmooth2 ∧
      LipschitzWith (9 : ℝ).toNNReal (gradient errataSmooth2) ∧
      let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 2]
      let s₁ := accIterLiteralMomCurr errataSmooth2 50 (1 / 9) x₀ 1
      let sub₁ := accSubphase (l1Composite errataSmooth2 50) (1 / 9) s₁.1 s₁.2
      let q := sub₁.2.1
      let q' := (accMomPhaseLiteralJ (1 / 9) s₁.1 q sub₁.2.2).1
      s₁ = (0, WithLp.toLp 2 ![(-3 : ℝ), -6]) ∧
        q = WithLp.toLp 2 ![(4 / 9 : ℝ), 0] ∧
        q' 0 = -5 / 9 ∧
        Real.sign (q 0 * q' 0) = -1 ∧
        ((0 < q 0 ∨ 0 < q' 0) ∧ (q 0 < 0 ∨ q' 0 < 0)) ∧
        gradient errataSmooth2 q' 0 + 50 ≠ gradient errataSmooth2 q' 0 - 50 := by
  refine ⟨by norm_num, by norm_num, by norm_num, errataSmooth2_contDiff,
    errataSmooth2_strongConvexOn, errataSmooth2_lipschitzWith_gradient, ?_⟩
  set f := l1Composite errataSmooth2 50
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 2]
  have hz0 : (0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![(0 : ℝ), 0] :=
    errataFin2_ext (by simp) (by simp)
  have htemp0 : subgradTemp f (1 / 9) x₀ = WithLp.toLp 2 ![(0 : ℝ), 0] :=
    errataSmooth2_subgradTemp_eq 1 2 0 0 (by norm_num [errataCoordSub50])
      (by norm_num [errataCoordSub50])
  have hsign0 : ∀ i : Fin 2, 0 ≤ Real.sign (subgradTemp f (1 / 9) x₀ i * x₀ i) := by
    intro i; rw [htemp0]; fin_cases i <;> simp
  have hsub0 : accSubphase f (1 / 9) x₀ 0 = (x₀, 0, 0) := by
    rw [accSubphase_of_forall_sign_nonneg hsign0, htemp0, ← hz0]
    exact Prod.ext rfl (Prod.ext rfl (errataFin2_ext (by simp) (by simp)))
  have hmom0 : accMomPhaseLiteralJ (1 / 9) x₀ 0 0 =
      ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 2))) := by
    unfold accMomPhaseLiteralJ; simp
  have hs1 : accIterLiteralMomCurr errataSmooth2 50 (1 / 9) x₀ 1 =
      (0, WithLp.toLp 2 ![(-3 : ℝ), -6]) := by
    change accStepLiteralMomCurr errataSmooth2 50 (1 / 9) (x₀, 0) = _
    unfold accStepLiteralMomCurr; dsimp only; rw [hsub0]; dsimp only; rw [hmom0]; dsimp only
    rw [inner_zero_right, ite_eq_left (le_refl 0), errataSqrt_one_div_nine]
    refine Prod.ext rfl (errataFin2_ext ?_ ?_) <;>
      (simp only [x₀, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
        Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num)
  have htemp1 : subgradTemp f (1 / 9) 0 = WithLp.toLp 2 ![(4 / 9 : ℝ), 0] := by
    rw [hz0]
    exact errataSmooth2_subgradTemp_eq 0 0 (4 / 9) 0 (by norm_num [errataCoordSub50])
      (by norm_num [errataCoordSub50])
  have hsign1 : ∀ i : Fin 2,
      0 ≤ Real.sign (subgradTemp f (1 / 9) 0 i * (0 : EuclideanSpace ℝ (Fin 2)) i) :=
    fun _ ↦ by simp
  have hsub1 : accSubphase f (1 / 9) 0 (WithLp.toLp 2 ![(-3 : ℝ), -6]) =
      (0, WithLp.toLp 2 ![(4 / 9 : ℝ), 0], WithLp.toLp 2 ![(-3 : ℝ), 0]) := by
    rw [accSubphase_of_forall_sign_nonneg hsign1, htemp1]
    exact Prod.ext rfl (Prod.ext rfl (errataFin2_ext (by norm_num) (by simp)))
  have hq'_val : (accMomPhaseLiteralJ (1 / 9) 0
        (WithLp.toLp 2 ![(4 / 9 : ℝ), 0]) (WithLp.toLp 2 ![(-3 : ℝ), 0])).1 =
      WithLp.toLp 2 ![(-5 / 9 : ℝ), 0] := by
    unfold accMomPhaseLiteralJ; rw [errataSqrt_one_div_nine]
    have hraw : WithLp.toLp 2 ![(4 / 9 : ℝ), 0] + (1 / 3 : ℝ) • WithLp.toLp 2 ![(-3 : ℝ), 0] =
        WithLp.toLp 2 ![(-5 / 9 : ℝ), 0] := errataFin2_ext (by simp; norm_num) (by simp)
    dsimp only; rw [hraw]
    have hex : ∃ i : Fin 2,
        Real.sign ((WithLp.toLp 2 ![(-5 / 9 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) i *
          (WithLp.toLp 2 ![(4 / 9 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) i) < 0 :=
      ⟨0, by
        simp only [Matrix.cons_val_zero]
        rw [Real.sign_of_neg (by norm_num)]; norm_num⟩
    rw [ite_eq_left hex]; exact errataFin2_ext (by simp) (by simp)
  dsimp only; rw [hs1]; dsimp only; rw [hsub1]; dsimp only; rw [hq'_val]
  refine ⟨rfl, rfl, rfl, ?_, ⟨Or.inl (by norm_num), Or.inr (by norm_num)⟩, by linarith⟩
  simp only [Matrix.cons_val_zero]; exact Real.sign_of_neg (by norm_num)

private lemma errataSmooth2_literalMomInit_step1 :
    accIterLiteralMomInit errataSmooth2 50 (1 / 9) (WithLp.toLp 2 ![(-1 : ℝ), -30]) 1 =
      (WithLp.toLp 2 ![(124 / 9 : ℝ), -20 / 9], WithLp.toLp 2 ![(124 / 3 : ℝ), 250 / 3]) := by
  set f := l1Composite errataSmooth2 50
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), -30]
  have htemp0 : subgradTemp f (1 / 9) x₀ = WithLp.toLp 2 ![(220 / 9 : ℝ), -20 / 9] :=
    errataSmooth2_subgradTemp_eq (-1) (-30) (220 / 9) (-20 / 9)
      (by norm_num [errataCoordSub50]) (by norm_num [errataCoordSub50])
  have hneg0 : ∃ i : Fin 2, Real.sign (subgradTemp f (1 / 9) x₀ i * x₀ i) < 0 :=
    ⟨0, by
      rw [htemp0]; simp only [x₀, Matrix.cons_val_zero]
      rw [Real.sign_of_neg (by norm_num)]; norm_num⟩
  have hc0_0 : (0 : Fin 2) ∈ signCrossCoords f (1 / 9) x₀ := by
    rw [mem_signCrossCoords_iff, htemp0]; simp only [x₀, Matrix.cons_val_zero]
    rw [Real.sign_of_neg (by norm_num)]; norm_num
  have hc0_1 : (1 : Fin 2) ∉ signCrossCoords f (1 / 9) x₀ := by
    rw [mem_signCrossCoords_iff, htemp0]; simp only [x₀, Matrix.cons_val_one]
    rw [Real.sign_of_pos (by norm_num)]; norm_num
  have hp1_0 : subgradPhase1Pt f (1 / 9) x₀ = WithLp.toLp 2 ![(0 : ℝ), -30] :=
    errataFin2_ext (by rw [subgradPhase1Pt_apply, ite_eq_left hc0_0]; rfl)
      (by rw [subgradPhase1Pt_apply, ite_eq_right hc0_1]; rfl)
  have hp2_0 : subgradPhase2Pt f (1 / 9) x₀ = WithLp.toLp 2 ![(124 / 9 : ℝ), -20 / 9] :=
    errataFin2_ext
      (by rw [subgradPhase2Pt_apply, subgradPhase2Dir_apply, ite_eq_left hc0_0, hp1_0,
            errataSmooth2_minNormSubgrad_eq]
          simp only [Matrix.cons_val_zero]; norm_num [errataCoordSub50])
      (by rw [subgradPhase2Pt_apply, subgradPhase2Dir_apply, ite_eq_right hc0_1, hp1_0,
            errataSmooth2_minNormSubgrad_eq]
          simp only [Matrix.cons_val_one]; norm_num [errataCoordSub50])
  have hnlt0 : ¬ (f (subgradPhase1Pt f (1 / 9) x₀) < f (subgradPhase2Pt f (1 / 9) x₀)) := by
    dsimp only [f]
    rw [hp1_0, hp2_0, l1Composite_apply, l1Composite_apply, errataSmooth2_apply,
      errataSmooth2_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hsub0 : accSubphase f (1 / 9) x₀ 0 =
      (WithLp.toLp 2 ![(0 : ℝ), -30], WithLp.toLp 2 ![(124 / 9 : ℝ), -20 / 9], 0) := by
    rw [accSubphase_of_exists_sign_neg hneg0, ite_eq_right hnlt0, hp1_0, hp2_0]
    exact Prod.ext rfl (Prod.ext rfl (errataFin2_ext (by simp) (by simp)))
  have hmom0 : accMomPhaseLiteralJ (1 / 9) x₀ (WithLp.toLp 2 ![(124 / 9 : ℝ), -20 / 9]) 0 =
      (WithLp.toLp 2 ![(124 / 9 : ℝ), -20 / 9], 0) := by
    unfold accMomPhaseLiteralJ
    have hn : ¬ ∃ i : Fin 2, Real.sign
        (((WithLp.toLp 2 ![(124 / 9 : ℝ), -20 / 9] : EuclideanSpace ℝ (Fin 2)) +
          Real.sqrt (1 / 9 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2))) i *
          (WithLp.toLp 2 ![(124 / 9 : ℝ), -20 / 9] : EuclideanSpace ℝ (Fin 2)) i) < 0 := by
      push Not; intro i; rw [smul_zero, add_zero]; fin_cases i
      · change 0 ≤ Real.sign ((124 / 9 : ℝ) * (124 / 9))
        rw [Real.sign_of_pos (by norm_num)]; norm_num
      · change 0 ≤ Real.sign ((-20 / 9 : ℝ) * (-20 / 9))
        rw [Real.sign_of_pos (by norm_num)]; norm_num
    rw [ite_eq_right hn]; simp
  change accStepLiteralMomInit errataSmooth2 50 (1 / 9) x₀ (x₀, 0) = _
  unfold accStepLiteralMomInit; dsimp only; rw [hsub0]; dsimp only; rw [hmom0]; dsimp only
  rw [inner_zero_right, ite_eq_left (le_refl 0), errataSqrt_one_div_nine]
  refine Prod.ext rfl (errataFin2_ext ?_ ?_) <;>
    (simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one];
     norm_num)

private lemma errataSmooth2_literalMomInit_step2 :
    accIterLiteralMomInit errataSmooth2 50 (1 / 9) (WithLp.toLp 2 ![(-1 : ℝ), -30]) 2 =
      (WithLp.toLp 2 ![(68 / 9 : ℝ), 0], WithLp.toLp 2 ![(-56 / 3 : ℝ), 0]) := by
  set f := l1Composite errataSmooth2 50
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), -30]
  have hs1 : accIterLiteralMomInit errataSmooth2 50 (1 / 9) x₀ 1 =
      (WithLp.toLp 2 ![(124 / 9 : ℝ), -20 / 9], WithLp.toLp 2 ![(124 / 3 : ℝ), 250 / 3]) :=
    errataSmooth2_literalMomInit_step1
  set x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(124 / 9 : ℝ), -20 / 9]
  set p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(124 / 3 : ℝ), 250 / 3]
  have htemp1 : subgradTemp f (1 / 9) x₁ = WithLp.toLp 2 ![(68 / 9 : ℝ), 32 / 9] :=
    errataSmooth2_subgradTemp_eq (124 / 9) (-20 / 9) (68 / 9) (32 / 9)
      (by norm_num [errataCoordSub50]) (by norm_num [errataCoordSub50])
  have hneg1 : ∃ i : Fin 2, Real.sign (subgradTemp f (1 / 9) x₁ i * x₁ i) < 0 :=
    ⟨1, by
      rw [htemp1]; simp only [x₁, Matrix.cons_val_one]
      rw [Real.sign_of_neg (by norm_num)]; norm_num⟩
  have hc1_0 : (0 : Fin 2) ∉ signCrossCoords f (1 / 9) x₁ := by
    rw [mem_signCrossCoords_iff, htemp1]; simp only [x₁, Matrix.cons_val_zero]
    rw [Real.sign_of_pos (by norm_num)]; norm_num
  have hc1_1 : (1 : Fin 2) ∈ signCrossCoords f (1 / 9) x₁ := by
    rw [mem_signCrossCoords_iff, htemp1]; simp only [x₁, Matrix.cons_val_one]
    rw [Real.sign_of_neg (by norm_num)]; norm_num
  have hp1_1 : subgradPhase1Pt f (1 / 9) x₁ = WithLp.toLp 2 ![(124 / 9 : ℝ), 0] :=
    errataFin2_ext (by rw [subgradPhase1Pt_apply, ite_eq_right hc1_0]; rfl)
      (by rw [subgradPhase1Pt_apply, ite_eq_left hc1_1]; rfl)
  have hp2_1 : subgradPhase2Pt f (1 / 9) x₁ = WithLp.toLp 2 ![(68 / 9 : ℝ), 0] :=
    errataFin2_ext
      (by rw [subgradPhase2Pt_apply, subgradPhase2Dir_apply, ite_eq_right hc1_0, hp1_1,
            errataSmooth2_minNormSubgrad_eq]
          simp only [Matrix.cons_val_zero]; norm_num [errataCoordSub50])
      (by rw [subgradPhase2Pt_apply, subgradPhase2Dir_apply, ite_eq_left hc1_1, hp1_1,
            errataSmooth2_minNormSubgrad_eq]
          simp only [Matrix.cons_val_one]; norm_num [errataCoordSub50])
  have hnlt1 : ¬ (f (subgradPhase1Pt f (1 / 9) x₁) < f (subgradPhase2Pt f (1 / 9) x₁)) := by
    dsimp only [f]
    rw [hp1_1, hp2_1, l1Composite_apply, l1Composite_apply, errataSmooth2_apply,
      errataSmooth2_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hsub1 : accSubphase f (1 / 9) x₁ p₁ =
      (WithLp.toLp 2 ![(124 / 9 : ℝ), 0], WithLp.toLp 2 ![(68 / 9 : ℝ), 0],
        WithLp.toLp 2 ![(124 / 3 : ℝ), 0]) := by
    rw [accSubphase_of_exists_sign_neg hneg1, ite_eq_right hnlt1, hp1_1, hp2_1]
    refine Prod.ext rfl (Prod.ext rfl (errataFin2_ext ?_ ?_))
    · change (if (0 : Fin 2) ∈ signCrossCoords f (1 / 9) x₁ then 0 else p₁ 0) = _
      rw [ite_eq_right hc1_0]; rfl
    · change (if (1 : Fin 2) ∈ signCrossCoords f (1 / 9) x₁ then 0 else p₁ 1) = _
      rw [ite_eq_left hc1_1]; rfl
  have hmom1 : accMomPhaseLiteralJ (1 / 9) x₀
      (WithLp.toLp 2 ![(68 / 9 : ℝ), 0]) (WithLp.toLp 2 ![(124 / 3 : ℝ), 0]) =
      (WithLp.toLp 2 ![(64 / 3 : ℝ), 0], WithLp.toLp 2 ![(124 / 3 : ℝ), 0]) := by
    unfold accMomPhaseLiteralJ; rw [errataSqrt_one_div_nine]
    have hraw :
        WithLp.toLp 2 ![(68 / 9 : ℝ), 0] + (1 / 3 : ℝ) • WithLp.toLp 2 ![(124 / 3 : ℝ), 0] =
        WithLp.toLp 2 ![(64 / 3 : ℝ), 0] := errataFin2_ext (by simp; norm_num) (by simp)
    dsimp only; rw [hraw]
    have hn : ¬ ∃ i : Fin 2,
        Real.sign ((WithLp.toLp 2 ![(64 / 3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) i *
          (WithLp.toLp 2 ![(68 / 9 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) i) < 0 := by
      push Not; intro i; fin_cases i
      · change 0 ≤ Real.sign ((64 / 3 : ℝ) * (68 / 9))
        rw [Real.sign_of_pos (by norm_num)]; norm_num
      · simp
    rw [ite_eq_right hn]
  change accStepLiteralMomInit errataSmooth2 50 (1 / 9) x₀
    (accIterLiteralMomInit errataSmooth2 50 (1 / 9) x₀ 1) = _
  rw [hs1]; unfold accStepLiteralMomInit; dsimp only
  rw [hsub1]; dsimp only; rw [hmom1]; dsimp only
  have hr_pos : ¬ (⟪accDirDeriv errataSmooth2 50
      (WithLp.toLp 2 ![(68 / 9 : ℝ), 0]) (WithLp.toLp 2 ![(64 / 3 : ℝ), 0]),
      WithLp.toLp 2 ![(124 / 3 : ℝ), 0]⟫_ℝ ≤ 0) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two,
      accDirDeriv_of_pos (Or.inl (by change (0 : ℝ) < 68 / 9; norm_num)),
      accDirDeriv_of_zero ⟨rfl, rfl⟩, errataSmooth2_gradient]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, add_zero]
    norm_num
  rw [ite_eq_right hr_pos, errataSqrt_one_div_nine]
  refine Prod.ext rfl (errataFin2_ext ?_ (by simp))
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Matrix.cons_val_zero]
  norm_num

/-- Companion counterexample for literal `J = { i | sign(q'_i · x_i) < 0 }` when `x_i` denotes the
fixed initial vector `x_i^0` across iterations: on `errataSmooth2` at step size `h = 1 / 9`
starting from `x₀ = ![-1, -30]` (`x₀ 0 < 0` and `x₀ 1 < 0`) with zero initial momentum, iteration
`k = 2` of `accIterLiteralMomInit` reaches `(x₂, p₂) = (![68 / 9, 0], ![-56 / 3, 0])`, where
`accSubphase` yields `q = ![308 / 81, 0]` and `accMomPhaseLiteralJ (1 / 9) x₀ q pMid` yields `q'`
with `q' 0 = -196 / 81`, violating `0 ≤ Real.sign (q 0 * q' 0)` and causing the positive and
negative clauses of `accDirDeriv` to overlap with
`gradient errataSmooth2 q' 0 + 50 ≠ gradient errataSmooth2 q' 0 - 50`. -/
theorem errata_literal_line27_init_counterexample :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), -30]
    let s₂ := accIterLiteralMomInit errataSmooth2 50 (1 / 9) x₀ 2
    let sub₂ := accSubphase (l1Composite errataSmooth2 50) (1 / 9) s₂.1 s₂.2
    let q := sub₂.2.1
    let q' := (accMomPhaseLiteralJ (1 / 9) x₀ q sub₂.2.2).1
    x₀ 0 < 0 ∧ x₀ 1 < 0 ∧
      s₂ = (WithLp.toLp 2 ![(68 / 9 : ℝ), 0], WithLp.toLp 2 ![(-56 / 3 : ℝ), 0]) ∧
      q = WithLp.toLp 2 ![(308 / 81 : ℝ), 0] ∧
      q' 0 = -196 / 81 ∧
      Real.sign (q 0 * q' 0) = -1 ∧
      ((0 < q 0 ∨ 0 < q' 0) ∧ (q 0 < 0 ∨ q' 0 < 0)) ∧
      gradient errataSmooth2 q' 0 + 50 ≠ gradient errataSmooth2 q' 0 - 50 := by
  set f := l1Composite errataSmooth2 50
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), -30]
  have hs2 : accIterLiteralMomInit errataSmooth2 50 (1 / 9) x₀ 2 =
      (WithLp.toLp 2 ![(68 / 9 : ℝ), 0], WithLp.toLp 2 ![(-56 / 3 : ℝ), 0]) :=
    errataSmooth2_literalMomInit_step2
  set x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(68 / 9 : ℝ), 0]
  set p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-56 / 3 : ℝ), 0]
  have htemp2 : subgradTemp f (1 / 9) x₂ = WithLp.toLp 2 ![(308 / 81 : ℝ), 0] :=
    errataSmooth2_subgradTemp_eq (68 / 9) 0 (308 / 81) 0
      (by norm_num [errataCoordSub50]) (by norm_num [errataCoordSub50])
  have hsign2 : ∀ i : Fin 2, 0 ≤ Real.sign (subgradTemp f (1 / 9) x₂ i * x₂ i) := by
    intro i; rw [htemp2]; fin_cases i
    · change 0 ≤ Real.sign ((308 / 81 : ℝ) * (68 / 9))
      rw [Real.sign_of_pos (by norm_num)]; norm_num
    · simp [x₂]
  have hsub2 : accSubphase f (1 / 9) x₂ p₂ =
      (x₂, WithLp.toLp 2 ![(308 / 81 : ℝ), 0], p₂) := by
    rw [accSubphase_of_forall_sign_nonneg hsign2, htemp2]
    exact Prod.ext rfl (Prod.ext rfl (errataFin2_ext (by norm_num) (by simp [p₂])))
  have hq'_val : (accMomPhaseLiteralJ (1 / 9) x₀
        (WithLp.toLp 2 ![(308 / 81 : ℝ), 0]) p₂).1 =
      WithLp.toLp 2 ![(-196 / 81 : ℝ), 0] := by
    unfold accMomPhaseLiteralJ; rw [errataSqrt_one_div_nine]
    have hraw : WithLp.toLp 2 ![(308 / 81 : ℝ), 0] + (1 / 3 : ℝ) • p₂ =
        WithLp.toLp 2 ![(-196 / 81 : ℝ), 0] :=
      errataFin2_ext (by simp [p₂]; norm_num) (by simp [p₂])
    dsimp only; rw [hraw]
    have hex : ∃ i : Fin 2,
        Real.sign ((WithLp.toLp 2 ![(-196 / 81 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) i *
          (WithLp.toLp 2 ![(308 / 81 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) i) < 0 :=
      ⟨0, by
        simp only [Matrix.cons_val_zero]
        rw [Real.sign_of_neg (by norm_num)]; norm_num⟩
    rw [ite_eq_left hex]
    refine errataFin2_ext ?_ (by simp)
    dsimp only
    split_ifs with hneg
    · exfalso
      change Real.sign ((-196 / 81 : ℝ) * (-1)) < 0 at hneg
      rw [Real.sign_of_pos (by norm_num)] at hneg; norm_num at hneg
    · norm_num
  dsimp only; rw [hs2]; dsimp only; rw [hsub2]; dsimp only; rw [hq'_val]
  refine ⟨by simp [x₀], by simp [x₀],
    rfl, rfl, rfl, ?_, ⟨Or.inl (by norm_num), Or.inr (by norm_num)⟩, by linarith⟩
  simp only [Matrix.cons_val_zero]; exact Real.sign_of_neg (by norm_num)

end ErrataCounterexamples

end Papers.arxiv_2302_12105
