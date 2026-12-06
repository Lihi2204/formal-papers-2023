module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Goujaud, Aymeric Dieuleveut,
   Adrien Taylor, "On Fundamental Proof Structures in First-Order Optimization",
   arXiv:2310.02015, https://arxiv.org/abs/2310.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2310_02015.Lyapunov.Rates

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# NAG Lyapunov Erratum Counterexample and Concrete `ℝ²` Witness

Formalization of the Section 6 erratum counterexample (missing square in line 712 of
`arxiv_version.tex`) and the concrete non-scalar
`EuclideanSpace ℝ (Fin 2)` witness for Nesterov Accelerated Gradient (`NAG`) convergence rates.

## Main declarations

* `Papers.arxiv_2310_02015.paperUnsquaredCompleteLyapunov`,
  `Papers.arxiv_2310_02015.paperUnsquaredCompleteLyapunov_def`:
  literal printed complete NAG Lyapunov expression from line 712 of `arxiv_version.tex`.
* `Papers.arxiv_2310_02015.counterexample_paperUnsquaredCompleteLyapunov_not_antitone`:
  formal counterexample demonstrating strict increase from `t = 1` to `t = 2` on `ℝ` for the
  un-squared middle norm formula.
* `Papers.arxiv_2310_02015.nagWitnessR2`:
  concrete nontrivial intended-domain witness in `EuclideanSpace ℝ (Fin 2)` verifying all
  hypotheses, Lyapunov monotonicity, and both `O(1 / T^2)` and `O(1 / T^3)` rates.

## Source correspondence

Read against `arxiv_version.tex`, Section 6:

* Complete potential display (line 712): `paperUnsquaredCompleteLyapunov`,
  `counterexample_paperUnsquaredCompleteLyapunov_not_antitone`.
* Concrete non-scalar `F_{0,L}` verification: `nagWitnessR2`.

## Formalization Notes

In `arXiv:2310.02015`, Section 6 (`arxiv_version.tex`, line 712), the middle summand inside the
complete NAG Lyapunov potential display is printed as `λ_{s+1} ‖∇f(y_s)‖` without the exponent
`2`, rather than `λ_{s+1} ‖∇f(y_s)‖^2`. With the un-squared norm, the potential strictly increases
from `t = 1` to `t = 2` on `f(u) = (1 / 4) u^2` (`L = 1`, `x_0 = 1`), proved in
`counterexample_paperUnsquaredCompleteLyapunov_not_antitone`. Squaring that term restores
monotonicity (`completeLyapunov_antitone`).
-/

public section

noncomputable section

open Finset Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2310_02015

/-! ### Source erratum counterexample (un-squared `‖g (y s)‖` in line 712) -/

section SourceErratum

variable {E : Type*} [NormedAddCommGroup E]

/-- Literal printed complete NAG Lyapunov formula from `arXiv:2310.02015` (Section 6, line 712),
carrying the un-squared middle gradient norm `nagLambda (s + 1) * ‖g (y s)‖`. -/
@[nolint defsWithUnderscore]
def paperUnsquaredCompleteLyapunov [Module ℝ E] (f : E → ℝ) (g : E → E) (L : ℝ) (x y : ℕ → E)
    (xStar : E) (t : ℕ) : ℝ :=
  naiveLyapunov f L x xStar t +
    ∑ s ∈ Finset.Ico 1 t,
      (1 / (2 * L)) * (nagLambda (s + 1) ^ 2 * ‖g (x (s + 1))‖ ^ 2 +
        nagLambda (s + 1) * ‖g (y s)‖ +
        nagLambda s ^ 2 * ‖g (y s) - g (x s)‖ ^ 2)

/-- Defining formula for `paperUnsquaredCompleteLyapunov`. -/
theorem paperUnsquaredCompleteLyapunov_def [Module ℝ E] (f : E → ℝ) (g : E → E) (L : ℝ)
    (x y : ℕ → E) (xStar : E) (t : ℕ) :
    paperUnsquaredCompleteLyapunov f g L x y xStar t =
      naiveLyapunov f L x xStar t +
        ∑ s ∈ Finset.Ico 1 t,
          (1 / (2 * L)) * (nagLambda (s + 1) ^ 2 * ‖g (x (s + 1))‖ ^ 2 +
            nagLambda (s + 1) * ‖g (y s)‖ +
            nagLambda s ^ 2 * ‖g (y s) - g (x s)‖ ^ 2) := by
  unfold paperUnsquaredCompleteLyapunov
  rfl

end SourceErratum

/-- **Counterexample to monotonicity of the literal un-squared formula (`arxiv_version.tex`,
line 712).** On the `1`-smooth convex quadratic `f(u) = (1 / 4) * u ^ 2` with gradient
`g(u) = (1 / 2) * u`, smoothness `L = 1`, minimizer `xStar = 0`, and initial point `x 0 = 1`,
every standing assumption of Section 6 holds, yet `paperUnsquaredCompleteLyapunov` strictly
increases from `t = 1` to `t = 2` (and hence fails to be antitone). -/
theorem counterexample_paperUnsquaredCompleteLyapunov_not_antitone :
    let f : ℝ → ℝ := fun u ↦ (1 / 4 : ℝ) * u ^ 2
    let g : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u
    let x := nagX (1 : ℝ) g (1 : ℝ)
    let y := nagY (1 : ℝ) g (1 : ℝ)
    ConvexOn ℝ univ f ∧
      (∀ z : ℝ, HasFDerivAt f (innerSL ℝ (g z)) z) ∧
      (∀ u v : ℝ, f v ≤ f u + ⟪g u, v - u⟫_ℝ + 1 / 2 * ‖v - u‖ ^ 2) ∧
      IsMinOn f univ (0 : ℝ) ∧
      IsNagSeq (1 : ℝ) g x y ∧
      paperUnsquaredCompleteLyapunov f g 1 x y 0 1 <
        paperUnsquaredCompleteLyapunov f g 1 x y 0 2 := by
  intro f g x y
  have hf_conv : ConvexOn ℝ univ f := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have hsq : 0 ≤ a * b * (u - v) ^ 2 := by positivity
    have hid : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
      calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
          = (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (u - v) ^ 2 := by ring
    linarith
  have hf_deriv : ∀ z : ℝ, HasFDerivAt f (innerSL ℝ (g z)) z := fun z ↦ by
    have hderiv : HasDerivAt f ((1 / 2 : ℝ) * z) z := by
      have hsq : HasDerivAt (fun u : ℝ ↦ u * u) (1 * z + z * 1) z :=
        (hasDerivAt_id z).mul (hasDerivAt_id z)
      convert hsq.const_mul (1 / 4 : ℝ) using 1
      · ext u
        simp [f, sq]
      · ring
    refine hderiv.hasFDerivAt.congr_fderiv ?_
    ext
    simp [g, mul_comm]
  have hf_ub : ∀ u v : ℝ, f v ≤ f u + ⟪g u, v - u⟫_ℝ + 1 / 2 * ‖v - u‖ ^ 2 := fun u v ↦ by
    simp only [f, g, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (v - u)]
  have hf_min : IsMinOn f univ (0 : ℝ) := by
    rw [isMinOn_univ_iff]
    intro u
    simp only [f]
    nlinarith [sq_nonneg u]
  have hnag : IsNagSeq (1 : ℝ) g x y := isNagSeq_nag 1 g 1
  refine ⟨hf_conv, hf_deriv, hf_ub, hf_min, hnag, ?_⟩
  have hcomplete := completeLyapunov_succ_sub_eq (f := f) (g := g) (x := x) (y := y)
    (xStar := (0 : ℝ)) zero_lt_one hnag (by simp [g]) (s := 1) le_rfl
  have hx0 : x 0 = 1 := nagX_zero 1 g 1
  have hy0 : y 0 = 1 := nagY_zero 1 g 1
  have hx1 : x 1 = 1 / 2 := by
    change nagX 1 g 1 1 = 1 / 2
    rw [nagX_succ, nagY_zero]
    simp [g]
    norm_num
  have hy1 : y 1 = 1 / 2 := by
    rw [hnag.y_one, hx1]
  have hx2 : x 2 = 1 / 4 := by
    change nagX 1 g 1 2 = 1 / 4
    rw [nagX_succ]
    change y 1 - (1 / 1 : ℝ) • g (y 1) = 1 / 4
    rw [hy1]
    simp [g]
    norm_num
  have hg_y1 : g (y 1) = 1 / 4 := by
    rw [hy1]
    simp [g]
    norm_num
  have hg_x2 : g (x 2) = 1 / 8 := by
    rw [hx2]
    simp [g]
    norm_num
  have hico1 : Finset.Ico 1 1 = ∅ := by decide
  have hico2 : Finset.Ico 1 2 = {1} := by decide
  have huns_diff :
      paperUnsquaredCompleteLyapunov f g 1 x y 0 2 -
          paperUnsquaredCompleteLyapunov f g 1 x y 0 1 =
        (completeLyapunov f g 1 x y 0 2 - completeLyapunov f g 1 x y 0 1) +
          (1 / (2 * 1 : ℝ)) * (nagLambda 2 * (‖g (y 1)‖ - ‖g (y 1)‖ ^ 2)) := by
    simp only [paperUnsquaredCompleteLyapunov_def, completeLyapunov_def, nagGradPenalty_def,
      hico1, hico2, Finset.sum_empty, Finset.sum_singleton]
    ring
  have hic1 : ic0L f g 1 (y 1) (x 2) = -(1 / 128 : ℝ) := by
    rw [ic0L_def, hg_y1, hg_x2, hy1, hx2]
    simp only [f, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    norm_num
  have hic2 : ic0L f g 1 (x 1) (y 1) = 0 := by
    rw [ic0L_def, hx1, hy1]
    simp
  have hic3 : ic0L f g 1 (0 : ℝ) (y 1) = -(1 / 32 : ℝ) := by
    rw [ic0L_def, hg_y1, hy1]
    simp only [f, g, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    norm_num
  have hlam2_sq : nagLambda 2 ^ 2 = nagLambda 2 + 1 := by
    have h := nagLambda_sq_sub 1
    rw [nagLambda_one] at h
    linarith
  have hlam2_pos : 0 < nagLambda 2 := nagLambda_pos 2 (by omega)
  have hlam2_lt : nagLambda 2 < 2 := by
    rw [nagLambda_succ, nagLambda_one]
    have hsqrt : Real.sqrt (1 / 4 + 1 ^ 2 : ℝ) < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  rw [hic1, hic2, hic3] at hcomplete
  rw [hg_y1] at huns_diff
  have hpen_val :
      (1 / (2 * 1 : ℝ)) * (nagLambda 2 * (‖(1 / 4 : ℝ)‖ - ‖(1 / 4 : ℝ)‖ ^ 2)) =
        nagLambda 2 * (3 / 32 : ℝ) := by
    simp only [Real.norm_eq_abs]
    ring
  rw [hpen_val] at huns_diff
  nlinarith

/-! ### Concrete nontrivial intended-domain witness in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) -/

section WitnessR2

private def witnessObjR2 (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (u 0) ^ 2 + (1 / 4 : ℝ) * (u 1) ^ 2

private def witnessGradR2 (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u 0, (1 / 2 : ℝ) * u 1]

private def witnessGradLinR2 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := witnessGradR2
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp [witnessGradR2]; ring
      map_smul' := fun c u ↦ by
        ext i
        fin_cases i <;> simp [witnessGradR2]; ring }

private def witnessInitR2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 : ℝ), (1 : ℝ)]

/-- **Concrete nontrivial intended-domain witness in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`):**
for `f(u) = (1 / 2) * u₀ ^ 2 + (1 / 4) * u₁ ^ 2`, `g(u) = (u₀, (1 / 2) * u₁)`, `L = 1`,
`xStar = 0`, and `x₀ = (1, 1)`, all Section 6 hypotheses hold simultaneously, the trajectory is
non-stationary (`x 1 ≠ x 0`), `completeLyapunov` is antitone, and both the `O(1 / T^2)`
suboptimality rate and `O(1 / T^3)` minimum squared-gradient-norm rate hold with
`‖x 0 - 0‖ ^ 2 = 2`. -/
theorem nagWitnessR2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x y : ℕ → EuclideanSpace ℝ (Fin 2)),
      ConvexOn ℝ univ f ∧
      (∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) ∧
      (∀ u v, f v ≤ f u + ⟪g u, v - u⟫_ℝ + (1 : ℝ) / 2 * ‖v - u‖ ^ 2) ∧
      IsMinOn f univ (0 : EuclideanSpace ℝ (Fin 2)) ∧
      IsNagSeq (1 : ℝ) g x y ∧
      x 1 ≠ x 0 ∧
      ‖x 0 - 0‖ ^ 2 = 2 ∧
      Antitone (completeLyapunov f g 1 x y 0) ∧
      (∀ T : ℕ, 1 ≤ T → f (x T) - f 0 ≤ 2 * (1 : ℝ) * ‖x 0 - 0‖ ^ 2 / ((T : ℝ) + 1) ^ 2) ∧
      (∀ T : ℕ, 2 ≤ T →
        (Finset.range (T + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos T)⟩
          (fun t ↦ ‖g (x t)‖ ^ 2) ≤
          12 * (1 : ℝ) ^ 2 * ‖x 0 - 0‖ ^ 2 / (T : ℝ) ^ 3) := by
  let x := nagX (1 : ℝ) witnessGradR2 witnessInitR2
  let y := nagY (1 : ℝ) witnessGradR2 witnessInitR2
  have hinner_eq : ∀ u v : EuclideanSpace ℝ (Fin 2),
      ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := fun u v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, mul_comm]
  have hnorm_sq_eq : ∀ u : EuclideanSpace ℝ (Fin 2),
      ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := fun u ↦ by
    rw [← real_inner_self_eq_norm_sq, hinner_eq]
    ring
  have hf_conv : ConvexOn ℝ univ witnessObjR2 := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [witnessObjR2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h0 : (a * u 0 + b * v 0) ^ 2 ≤ a * (u 0) ^ 2 + b * (v 0) ^ 2 := by
      have hsq : 0 ≤ a * b * (u 0 - v 0) ^ 2 := by positivity
      have hid : a * (u 0) ^ 2 + b * (v 0) ^ 2 - (a * u 0 + b * v 0) ^ 2 =
          a * b * (u 0 - v 0) ^ 2 := by
        calc a * (u 0) ^ 2 + b * (v 0) ^ 2 - (a * u 0 + b * v 0) ^ 2
            = (a + b) * (a * (u 0) ^ 2 + b * (v 0) ^ 2) - (a * u 0 + b * v 0) ^ 2 := by
              rw [hab, one_mul]
          _ = a * b * (u 0 - v 0) ^ 2 := by ring
      linarith
    have h1 : (a * u 1 + b * v 1) ^ 2 ≤ a * (u 1) ^ 2 + b * (v 1) ^ 2 := by
      have hsq : 0 ≤ a * b * (u 1 - v 1) ^ 2 := by positivity
      have hid : a * (u 1) ^ 2 + b * (v 1) ^ 2 - (a * u 1 + b * v 1) ^ 2 =
          a * b * (u 1 - v 1) ^ 2 := by
        calc a * (u 1) ^ 2 + b * (v 1) ^ 2 - (a * u 1 + b * v 1) ^ 2
            = (a + b) * (a * (u 1) ^ 2 + b * (v 1) ^ 2) - (a * u 1 + b * v 1) ^ 2 := by
              rw [hab, one_mul]
          _ = a * b * (u 1 - v 1) ^ 2 := by ring
      linarith
    linarith
  have hf_deriv : ∀ z : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt witnessObjR2 (innerSL ℝ (witnessGradR2 z)) z := fun z ↦ by
    have hquad : witnessObjR2 = fun u ↦ (1 / 2 : ℝ) * ⟪u, witnessGradLinR2 u⟫_ℝ := by
      ext u
      rw [hinner_eq]
      simp only [witnessObjR2, witnessGradLinR2, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, witnessGradR2]
      change (1 / 2 : ℝ) * (u 0) ^ 2 + (1 / 4 : ℝ) * (u 1) ^ 2 =
        (1 / 2 : ℝ) * (u 0 * u 0 + u 1 * ((1 / 2 : ℝ) * u 1))
      ring
    rw [hquad]
    refine (((hasFDerivAt_id z).inner ℝ witnessGradLinR2.hasFDerivAt).const_mul
      (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      smul_eq_mul, innerSL_apply_apply, hinner_eq, witnessGradLinR2,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, witnessGradR2,
      id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hf_ub : ∀ u v : EuclideanSpace ℝ (Fin 2),
      witnessObjR2 v ≤ witnessObjR2 u + ⟪witnessGradR2 u, v - u⟫_ℝ +
        (1 : ℝ) / 2 * ‖v - u‖ ^ 2 := fun u v ↦ by
    rw [hinner_eq, hnorm_sq_eq]
    simp only [witnessObjR2, witnessGradR2, PiLp.sub_apply]
    change (1 / 2 : ℝ) * (v 0) ^ 2 + (1 / 4 : ℝ) * (v 1) ^ 2 ≤
      (1 / 2 : ℝ) * (u 0) ^ 2 + (1 / 4 : ℝ) * (u 1) ^ 2 +
        (u 0 * (v 0 - u 0) + (1 / 2 : ℝ) * u 1 * (v 1 - u 1)) +
        1 / 2 * ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2)
    nlinarith [sq_nonneg (v 1 - u 1)]
  have hf_min : IsMinOn witnessObjR2 univ (0 : EuclideanSpace ℝ (Fin 2)) := by
    rw [isMinOn_univ_iff]
    intro u
    simp only [witnessObjR2, PiLp.zero_apply]
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hnag : IsNagSeq (1 : ℝ) witnessGradR2 x y := isNagSeq_nag 1 witnessGradR2 witnessInitR2
  have hx0 : x 0 = witnessInitR2 := nagX_zero 1 witnessGradR2 witnessInitR2
  have hx1_ne : x 1 ≠ x 0 := by
    intro heq
    have h0 := congrFun (congrArg WithLp.ofLp heq) (0 : Fin 2)
    have hstep : x 1 = witnessInitR2 - (1 / 1 : ℝ) • witnessGradR2 witnessInitR2 := by
      change nagX 1 witnessGradR2 witnessInitR2 1 = _
      rw [nagX_succ, nagY_zero]
    rw [hstep, hx0] at h0
    change witnessInitR2 0 - (1 / 1 : ℝ) * (witnessGradR2 witnessInitR2) 0 = witnessInitR2 0 at h0
    simp only [witnessInitR2, witnessGradR2] at h0
    norm_num at h0
  have hnorm0 : ‖x 0 - 0‖ ^ 2 = 2 := by
    rw [sub_zero, hx0, hnorm_sq_eq]
    change (witnessInitR2 0) ^ 2 + (witnessInitR2 1) ^ 2 = 2
    simp only [witnessInitR2]
    norm_num
  refine ⟨witnessObjR2, witnessGradR2, x, y, hf_conv, hf_deriv, hf_ub, hf_min, hnag,
    hx1_ne, hnorm0,
    completeLyapunov_antitone zero_lt_one hf_conv hf_deriv hf_ub hf_min hnag,
    fun T hT ↦ nag_suboptimality_rate zero_lt_one hf_conv hf_deriv hf_ub hf_min hnag hT,
    fun T hT ↦ nag_inf_grad_norm_sq_rate zero_lt_one hf_conv hf_deriv hf_ub hf_min hnag hT⟩

end WitnessR2

end Papers.arxiv_2310_02015
