module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam M Tahir, "On the mixed monotonicity of
   polynomial functions", arXiv:2312.15517v2, https://arxiv.org/abs/2312.15517. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2312_15517.Defs
public import Papers.arxiv_2312_15517.Examples
public import Papers.arxiv_2312_15517.MultivariatePoly
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2312_15517.MixedMonotonicity

/-!
# Section 6.4 (Example 4): Multivariate Polynomial Function

This module formalizes Section 6.4 (Example 4: Multivariate polynomial function) of Adam M. Tahir,
"On the mixed monotonicity of polynomial functions" (`arXiv:2312.15517v2`, `autosam.tex:573-605`),
verified under standard Lean axioms:

- **Example 4 polynomial (`ex4MultivarPoly`, `eval_ex4MultivarPoly`)**:
  The bivariate monomial `p_m(x) = x₁ x₂` on `ℝ²` (`Fin 2 → ℝ`).
- **Exact `g_sq = g₁ - 1` construction (`ex4SqDecomp`, `isMixedMonotoneDecomp_ex4SqDecomp`,
  `ex4FromG1Decomp`, `isMixedMonotoneDecomp_ex4FromG1`, `ex4FromG1Decomp_eq`)**:
  Applying Lemma 4 (`productDecomp`) with `g_sq(u, v) = g₁(u, v) - 1` (`autosam.tex:587`).
- **Exact `√2` SDP construction (`ex4SqSqrt2Decomp`, `isMixedMonotoneDecomp_ex4SqSqrt2Decomp`,
  `ex4ExactSqrt2Decomp`, `isMixedMonotoneDecomp_ex4ExactSqrt2`, `ex4ExactSqrt2Decomp_eq`)**:
  The unrounded `√2`-parameterized quadratic decomposition yielding the exact coefficients that
  match `\label{e:multivar}` (`autosam.tex:580-585`) to 4 significant digits, together with the
  exact corrected partial-derivative SOS identities corresponding to `autosam.tex:594-603`.
- **Literal printed Eq. `\eqref{e:multivar}` (`ex4PrintedMultivarDecomp`,
  `not_isMixedMonotoneDecomp_ex4PrintedMultivar`, `ex4PrintedMultivar_monotone_fst`,
  `ex4PrintedMultivar_antitone_snd`)**:
  Proof that the literal printed coefficients fail the diagonal condition `g(x, x) = p_m(x)` at
  `![1, 0]` due to the `0.058934 x₁³` typo (`(1/250000) x₁³` residual), while monotonicity in `x`
  and antitonicity in `y` hold globally on `ℝ²` via exact rational sum-of-squares certificates.
-/

namespace Papers.arxiv_2312_15517

open Polynomial Set

public section

private lemma isMixedMonotoneDecomp_coordProj (i : Fin 2) :
    IsMixedMonotoneDecomp (Set.univ : Set (Fin 2 → ℝ))
      (fun x : Fin 2 → ℝ => x i) (fun x _ => x i) := by
  rw [isMixedMonotoneDecomp_iff]
  refine ⟨fun _ _ => rfl, ?_, fun _ _ _ _ _ _ _ => le_rfl⟩
  intro x₁ _ x₂ _ _ _ hx
  exact hx i

private lemma fin2_eta (x : Fin 2 → ℝ) : ![x 0, x 1] = x := by
  ext i
  fin_cases i <;> rfl

private lemma sq_sqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma hasDerivAt_cubic (a0 a1 a2 a3 x : ℝ) :
    HasDerivAt (fun t : ℝ => a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3)
      (a1 + 2 * a2 * x + 3 * a3 * x ^ 2) x := by
  let q : ℝ[X] :=
    C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3
  have hq : q.eval = fun t : ℝ => a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 := by
    ext t
    simp [q]
  have hd : (Polynomial.derivative q).eval x = a1 + 2 * a2 * x + 3 * a3 * x ^ 2 := by
    simp [q]
    ring
  simpa only [hq, hd] using q.hasDerivAt x

private lemma monotone_cubic (a0 a1 a2 a3 : ℝ)
    (hderiv : ∀ t : ℝ, 0 ≤ a1 + 2 * a2 * t + 3 * a3 * t ^ 2) :
    Monotone (fun t : ℝ => a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3) := by
  let q : ℝ[X] :=
    C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3
  have hq : Monotone q.eval := by
    refine monotone_of_deriv_nonneg q.differentiable fun t => ?_
    rw [(q.hasDerivAt t).deriv]
    have hval : (Polynomial.derivative q).eval t = a1 + 2 * a2 * t + 3 * a3 * t ^ 2 := by
      simp [q]
      ring
    rw [hval]
    exact hderiv t
  simpa [q] using hq

private lemma antitone_cubic (a0 a1 a2 a3 : ℝ)
    (hderiv : ∀ t : ℝ, a1 + 2 * a2 * t + 3 * a3 * t ^ 2 ≤ 0) :
    Antitone (fun t : ℝ => a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3) := by
  have hm := monotone_cubic (-a0) (-a1) (-a2) (-a3) fun t => by linarith [hderiv t]
  intro t₂ t₁ ht
  have h := hm ht
  dsimp at h
  linarith

/-! ### Example 4 Polynomial `p_m(x) = x₁ x₂` -/

/-- Multivariate monomial `p_m(x) = x₁ x₂` from Section 6.4 / Example 4
(`autosam.tex:573-577`), represented in `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def ex4MultivarPoly : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 * MvPolynomial.X 1

/-- Definitional unfolding of `ex4MultivarPoly`. -/
theorem ex4MultivarPoly_def :
    ex4MultivarPoly = MvPolynomial.X 0 * MvPolynomial.X 1 := by rfl

/-- Evaluation of `ex4MultivarPoly` at `x : Fin 2 → ℝ` gives `x 0 * x 1`. -/
@[simp]
theorem eval_ex4MultivarPoly (x : Fin 2 → ℝ) :
    MvPolynomial.eval x ex4MultivarPoly = x 0 * x 1 := by
  simp [ex4MultivarPoly]

/-! ### Exact Construction via `g_sq = g₁ - 1` (`autosam.tex:587`) -/

/-- Quadratic decomposition function `g_sq(u, v) = g₁(u, v) - 1` obtained by subtracting `1` from
Example 1's decomposition function `ex1Decomp` (`autosam.tex:587`). -/
noncomputable def ex4SqDecomp (u v : ℝ) : ℝ :=
  ex1Decomp u v - 1

/-- Definitional unfolding of `ex4SqDecomp`. -/
theorem ex4SqDecomp_def (u v : ℝ) :
    ex4SqDecomp u v = ex1Decomp u v - 1 := by rfl

/-- `ex4SqDecomp` is a global mixed monotone decomposition function for `z ↦ z ^ 2` on `ℝ`,
derived directly from `isMixedMonotoneDecomp_ex1`. -/
theorem isMixedMonotoneDecomp_ex4SqDecomp :
    IsMixedMonotoneDecomp (Set.univ : Set ℝ) (fun z : ℝ => z ^ 2) ex4SqDecomp := by
  have hsub := isMixedMonotoneDecomp_ex1.sub
    (IsMixedMonotoneDecomp.const (Set.univ : Set ℝ) (1 : ℝ))
  have hdiag := ((isMixedMonotoneDecomp_iff _ _ _).mp isMixedMonotoneDecomp_ex1).1
  have hf_eq : (fun z : ℝ => ex1Poly.eval z - 1) = fun z : ℝ => z ^ 2 := by
    ext z
    rw [← hdiag z (mem_univ z), ex1Decomp_def]
    ring
  have hg_eq : (fun u v : ℝ => ex1Decomp u v - 1) = ex4SqDecomp := by
    ext u v
    rfl
  simpa only [hf_eq, hg_eq] using hsub

/-- Exact bivariate decomposition function for `p_m(x) = x₁ x₂` obtained by applying Lemma 4
(`productDecomp`) to the coordinate projections and `ex4SqDecomp` (`autosam.tex:578,587`). -/
noncomputable def ex4FromG1Decomp (x y : Fin 2 → ℝ) : ℝ :=
  productDecomp ex4SqDecomp (fun z _ => z 0) (fun z _ => z 1) x y

/-- Definitional unfolding of `ex4FromG1Decomp`. -/
theorem ex4FromG1Decomp_def (x y : Fin 2 → ℝ) :
    ex4FromG1Decomp x y =
      productDecomp ex4SqDecomp (fun z _ => z 0) (fun z _ => z 1) x y := by rfl

/-- `ex4FromG1Decomp` is a global mixed monotone decomposition function for `ex4MultivarPoly` on
`ℝ²`, proved via Lemma 4 (`isMixedMonotoneDecomp_productDecomp`). -/
theorem isMixedMonotoneDecomp_ex4FromG1 :
    IsMixedMonotoneDecomp (Set.univ : Set (Fin 2 → ℝ))
      (fun x => MvPolynomial.eval x ex4MultivarPoly) ex4FromG1Decomp := by
  have hprod := isMixedMonotoneDecomp_productDecomp
    (isMixedMonotoneDecomp_coordProj 0) (isMixedMonotoneDecomp_coordProj 1)
    isMixedMonotoneDecomp_ex4SqDecomp
  have hf_eq : (fun x : Fin 2 → ℝ => x 0 * x 1) =
      fun x => MvPolynomial.eval x ex4MultivarPoly := by
    ext x
    exact (eval_ex4MultivarPoly x).symm
  have hg_eq : productDecomp ex4SqDecomp (fun z _ => z 0) (fun z _ => z 1) =
      ex4FromG1Decomp := by
    ext x y
    rfl
  simpa only [hf_eq, hg_eq] using hprod

/-- Explicit expanded polynomial form of `ex4FromG1Decomp` with exact `1/4`, `1/8`, and `1/12`
rational coefficients (`autosam.tex:587`). -/
theorem ex4FromG1Decomp_eq (x y : Fin 2 → ℝ) :
    ex4FromG1Decomp x y =
      -(1 / 4 : ℝ) * y 1 - (1 / 4 : ℝ) * y 0 + (1 / 4 : ℝ) * x 1 + (1 / 4 : ℝ) * x 0 +
      (1 / 4 : ℝ) * y 0 * y 1 + (1 / 4 : ℝ) * x 1 * y 0 +
      (1 / 4 : ℝ) * x 0 * y 1 + (1 / 4 : ℝ) * x 0 * x 1 -
      (1 / 12 : ℝ) * y 1 ^ 3 - (1 / 8 : ℝ) * y 0 * y 1 ^ 2 -
      (1 / 8 : ℝ) * y 0 ^ 2 * y 1 - (1 / 12 : ℝ) * y 0 ^ 3 +
      (1 / 8 : ℝ) * x 1 * y 0 ^ 2 - (1 / 8 : ℝ) * x 1 ^ 2 * y 0 + (1 / 12 : ℝ) * x 1 ^ 3 +
      (1 / 8 : ℝ) * x 0 * y 1 ^ 2 + (1 / 8 : ℝ) * x 0 * x 1 ^ 2 -
      (1 / 8 : ℝ) * x 0 ^ 2 * y 1 + (1 / 8 : ℝ) * x 0 ^ 2 * x 1 + (1 / 12 : ℝ) * x 0 ^ 3 := by
  rw [ex4FromG1Decomp_def, productDecomp_def, ex4SqDecomp_def, ex4SqDecomp_def,
    ex1Decomp_def, ex1Decomp_def]
  ring

/-! ### Exact `√2` SDP Construction Matching `\label{e:multivar}` (`autosam.tex:580-585`) -/

/-- Exact `√2`-parameterized decomposition function for `z ↦ z ^ 2` corresponding to the
numerical SDP solution underlying `\label{e:multivar}` (`autosam.tex:580-585`). -/
noncomputable def ex4SqSqrt2Decomp (u v : ℝ) : ℝ :=
  (u ^ 3 - v ^ 3) / (6 * Real.sqrt 2) + (u ^ 2 + v ^ 2) / 2 + (u - v) / Real.sqrt 2

/-- Definitional unfolding of `ex4SqSqrt2Decomp`. -/
theorem ex4SqSqrt2Decomp_def (u v : ℝ) :
    ex4SqSqrt2Decomp u v =
      (u ^ 3 - v ^ 3) / (6 * Real.sqrt 2) + (u ^ 2 + v ^ 2) / 2 + (u - v) / Real.sqrt 2 := by
  rfl

/-- Exact sum-of-squares factorization of the partial derivative `∂/∂u ex4SqSqrt2Decomp`:
`u ^ 2 / (2 * √2) + u + 1 / √2 = (u + √2) ^ 2 / (2 * √2)`. -/
theorem ex4SqSqrt2Decomp_deriv_sos (u : ℝ) :
    u ^ 2 / (2 * Real.sqrt 2) + u + 1 / Real.sqrt 2 =
      (u + Real.sqrt 2) ^ 2 / (2 * Real.sqrt 2) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]
  ring_nf
  rw [hsq]
  ring

/-- `ex4SqSqrt2Decomp` is a global mixed monotone decomposition function for `z ↦ z ^ 2` on `ℝ`. -/
theorem isMixedMonotoneDecomp_ex4SqSqrt2Decomp :
    IsMixedMonotoneDecomp (Set.univ : Set ℝ) (fun z : ℝ => z ^ 2) ex4SqSqrt2Decomp := by
  let q : ℝ[X] :=
    C (1 / (6 * Real.sqrt 2)) * X ^ 3 + C (1 / 2) * X ^ 2 + C (1 / Real.sqrt 2) * X
  let r : ℝ[X] :=
    C (1 / (6 * Real.sqrt 2)) * X ^ 3 - C (1 / 2) * X ^ 2 + C (1 / Real.sqrt 2) * X
  have hqr : ∀ u v : ℝ, ex4SqSqrt2Decomp u v = q.eval u - r.eval v := by
    intro u v
    rw [ex4SqSqrt2Decomp_def]
    simp only [q, r, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    ring
  have hq_mono : Monotone q.eval := by
    refine monotone_of_deriv_nonneg q.differentiable fun u => ?_
    rw [(q.hasDerivAt u).deriv]
    have hval : (Polynomial.derivative q).eval u =
        u ^ 2 / (2 * Real.sqrt 2) + u + 1 / Real.sqrt 2 := by
      simp [q]
      ring
    rw [hval, ex4SqSqrt2Decomp_deriv_sos]
    positivity
  have hr_mono : Monotone r.eval := by
    refine monotone_of_deriv_nonneg r.differentiable fun v => ?_
    rw [(r.hasDerivAt v).deriv]
    have hval : (Polynomial.derivative r).eval v =
        (-v) ^ 2 / (2 * Real.sqrt 2) + (-v) + 1 / Real.sqrt 2 := by
      simp [r]
      ring
    rw [hval, ex4SqSqrt2Decomp_deriv_sos]
    positivity
  rw [isMixedMonotoneDecomp_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro u _
    rw [ex4SqSqrt2Decomp_def]
    ring
  · intro u₁ _ u₂ _ v _ hu
    rw [hqr, hqr]
    linarith [hq_mono hu]
  · intro u _ v₁ _ v₂ _ hv
    rw [hqr, hqr]
    linarith [hr_mono hv]

/-- Exact `√2`-based decomposition function for `p_m(x) = x₁ x₂` matching Eq. `\eqref{e:multivar}`
(`autosam.tex:580-585`) to 4 significant digits. -/
noncomputable def ex4ExactSqrt2Decomp (x y : Fin 2 → ℝ) : ℝ :=
  productDecomp ex4SqSqrt2Decomp (fun z _ => z 0) (fun z _ => z 1) x y

/-- Definitional unfolding of `ex4ExactSqrt2Decomp`. -/
theorem ex4ExactSqrt2Decomp_def (x y : Fin 2 → ℝ) :
    ex4ExactSqrt2Decomp x y =
      productDecomp ex4SqSqrt2Decomp (fun z _ => z 0) (fun z _ => z 1) x y := by rfl

/-- `ex4ExactSqrt2Decomp` is a global mixed monotone decomposition function for `ex4MultivarPoly` on
`ℝ²`, proved via Lemma 4 (`isMixedMonotoneDecomp_productDecomp`). -/
theorem isMixedMonotoneDecomp_ex4ExactSqrt2 :
    IsMixedMonotoneDecomp (Set.univ : Set (Fin 2 → ℝ))
      (fun x => MvPolynomial.eval x ex4MultivarPoly) ex4ExactSqrt2Decomp := by
  have hprod := isMixedMonotoneDecomp_productDecomp
    (isMixedMonotoneDecomp_coordProj 0) (isMixedMonotoneDecomp_coordProj 1)
    isMixedMonotoneDecomp_ex4SqSqrt2Decomp
  have hf_eq : (fun x : Fin 2 → ℝ => x 0 * x 1) =
      fun x => MvPolynomial.eval x ex4MultivarPoly := by
    ext x
    exact (eval_ex4MultivarPoly x).symm
  have hg_eq : productDecomp ex4SqSqrt2Decomp (fun z _ => z 0) (fun z _ => z 1) =
      ex4ExactSqrt2Decomp := by
    ext x y
    rfl
  simpa only [hf_eq, hg_eq] using hprod

/-- Explicit expanded polynomial form of `ex4ExactSqrt2Decomp` with exact coefficients
`√2/4 ≈ 0.3536`, `1/4 = 0.25`, `√2/16 ≈ 0.08839`, and `√2/24 ≈ 0.05893` matching
`\label{e:multivar}` (`autosam.tex:580-585`) to 4 significant digits. -/
theorem ex4ExactSqrt2Decomp_eq (x y : Fin 2 → ℝ) :
    ex4ExactSqrt2Decomp x y =
      -(Real.sqrt 2 / 4) * y 1 - (Real.sqrt 2 / 4) * y 0 +
      (Real.sqrt 2 / 4) * x 1 + (Real.sqrt 2 / 4) * x 0 +
      (1 / 4 : ℝ) * y 0 * y 1 + (1 / 4 : ℝ) * x 1 * y 0 +
      (1 / 4 : ℝ) * x 0 * y 1 + (1 / 4 : ℝ) * x 0 * x 1 -
      (Real.sqrt 2 / 24) * y 1 ^ 3 - (Real.sqrt 2 / 16) * y 0 * y 1 ^ 2 -
      (Real.sqrt 2 / 16) * y 0 ^ 2 * y 1 - (Real.sqrt 2 / 24) * y 0 ^ 3 +
      (Real.sqrt 2 / 16) * x 1 * y 0 ^ 2 - (Real.sqrt 2 / 16) * x 1 ^ 2 * y 0 +
      (Real.sqrt 2 / 24) * x 1 ^ 3 +
      (Real.sqrt 2 / 16) * x 0 * y 1 ^ 2 + (Real.sqrt 2 / 16) * x 0 * x 1 ^ 2 -
      (Real.sqrt 2 / 16) * x 0 ^ 2 * y 1 + (Real.sqrt 2 / 16) * x 0 ^ 2 * x 1 +
      (Real.sqrt 2 / 24) * x 0 ^ 3 := by
  have hdiv : ∀ a : ℝ, a / Real.sqrt 2 = a * Real.sqrt 2 / 2 := by
    intro a
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]
    ring_nf
    rw [sq_sqrt2]
  have hdiv6 : ∀ a : ℝ, a / (6 * Real.sqrt 2) = a * Real.sqrt 2 / 12 := by
    intro a
    rw [div_mul_eq_div_div, hdiv]
    ring
  rw [ex4ExactSqrt2Decomp_def, productDecomp_def, ex4SqSqrt2Decomp_def, ex4SqSqrt2Decomp_def,
    hdiv, hdiv, hdiv6, hdiv6]
  ring

/-! #### Exact Corrected Partial-Derivative SOS Identities (`autosam.tex:594-603`) -/

/-- Exact corrected sum-of-squares identity for `∂g/∂x₁` (`autosam.tex:594-595`), repairing the
sign typo on `x₂` inside the second squared term (`(√2/4)^(1/2) ≈ 0.5946`,
`(√2/32)^(1/2) ≈ 0.2102`, `2(√2/32)^(1/2) ≈ 0.4204`), alongside the `productDecomp` chain-rule
SOS form. -/
theorem ex4ExactSqrt2Decomp_deriv_x0_sos (x y : Fin 2 → ℝ) :
    Real.sqrt 2 / 4 + (1 / 4 : ℝ) * y 1 + (1 / 4 : ℝ) * x 1 +
      (Real.sqrt 2 / 16) * y 1 ^ 2 + (Real.sqrt 2 / 16) * x 1 ^ 2 -
      (Real.sqrt 2 / 8) * x 0 * y 1 + (Real.sqrt 2 / 8) * x 0 * x 1 +
      (Real.sqrt 2 / 8) * x 0 ^ 2 =
      (Real.sqrt 2 / 4) * (1 + (x 1 + y 1) / (2 * Real.sqrt 2)) ^ 2 +
        (Real.sqrt 2 / 32) * (y 1 - x 1 - 2 * x 0) ^ 2 ∧
    (Real.sqrt 2 / 4) * (1 + (x 1 + y 1) / (2 * Real.sqrt 2)) ^ 2 +
        (Real.sqrt 2 / 32) * (y 1 - x 1 - 2 * x 0) ^ 2 =
      (x 0 + x 1 + Real.sqrt 2) ^ 2 / (8 * Real.sqrt 2) +
        (-x 0 + y 1 + Real.sqrt 2) ^ 2 / (8 * Real.sqrt 2) := by
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  constructor <;> · field_simp [hne]; ring_nf; simp only [sq_sqrt2]; ring

/-- Partial derivative `∂g/∂x₁` (`x 0`) of `ex4ExactSqrt2Decomp` expressed in exact corrected SOS
form (`autosam.tex:594-595`). -/
theorem ex4ExactSqrt2Decomp_hasDerivAt_x0 (x y : Fin 2 → ℝ) :
    HasDerivAt (fun t => ex4ExactSqrt2Decomp (Function.update x 0 t) y)
      ((Real.sqrt 2 / 4) * (1 + (x 1 + y 1) / (2 * Real.sqrt 2)) ^ 2 +
        (Real.sqrt 2 / 32) * (y 1 - x 1 - 2 * x 0) ^ 2) (x 0) := by
  let c0 : ℝ :=
    -(Real.sqrt 2 / 4) * y 1 - (Real.sqrt 2 / 4) * y 0 +
      (Real.sqrt 2 / 4) * x 1 + (1 / 4 : ℝ) * y 0 * y 1 + (1 / 4 : ℝ) * x 1 * y 0 -
      (Real.sqrt 2 / 24) * y 1 ^ 3 - (Real.sqrt 2 / 16) * y 0 * y 1 ^ 2 -
      (Real.sqrt 2 / 16) * y 0 ^ 2 * y 1 - (Real.sqrt 2 / 24) * y 0 ^ 3 +
      (Real.sqrt 2 / 16) * x 1 * y 0 ^ 2 - (Real.sqrt 2 / 16) * x 1 ^ 2 * y 0 +
      (Real.sqrt 2 / 24) * x 1 ^ 3
  have hfun : (fun t : ℝ => ex4ExactSqrt2Decomp (Function.update x 0 t) y) =
      fun t : ℝ =>
        c0 +
        (Real.sqrt 2 / 4 + (1 / 4 : ℝ) * y 1 + (1 / 4 : ℝ) * x 1 +
          (Real.sqrt 2 / 16) * y 1 ^ 2 + (Real.sqrt 2 / 16) * x 1 ^ 2) * t +
        ((Real.sqrt 2 / 16) * (x 1 - y 1)) * t ^ 2 +
        (Real.sqrt 2 / 24) * t ^ 3 := by
    ext t
    rw [ex4ExactSqrt2Decomp_eq]
    have h0 : Function.update x 0 t 0 = t := Function.update_self 0 t x
    have h1 : Function.update x 0 t 1 = x 1 := Function.update_of_ne (by decide) t x
    rw [h0, h1]
    dsimp only [c0]
    ring
  rw [hfun]
  have hd := hasDerivAt_cubic c0
    (Real.sqrt 2 / 4 + (1 / 4 : ℝ) * y 1 + (1 / 4 : ℝ) * x 1 +
      (Real.sqrt 2 / 16) * y 1 ^ 2 + (Real.sqrt 2 / 16) * x 1 ^ 2)
    ((Real.sqrt 2 / 16) * (x 1 - y 1)) (Real.sqrt 2 / 24) (x 0)
  have hval :
      (Real.sqrt 2 / 4 + (1 / 4 : ℝ) * y 1 + (1 / 4 : ℝ) * x 1 +
          (Real.sqrt 2 / 16) * y 1 ^ 2 + (Real.sqrt 2 / 16) * x 1 ^ 2) +
        2 * ((Real.sqrt 2 / 16) * (x 1 - y 1)) * x 0 + 3 * (Real.sqrt 2 / 24) * x 0 ^ 2 =
        (Real.sqrt 2 / 4) * (1 + (x 1 + y 1) / (2 * Real.sqrt 2)) ^ 2 +
          (Real.sqrt 2 / 32) * (y 1 - x 1 - 2 * x 0) ^ 2 := by
    rw [← (ex4ExactSqrt2Decomp_deriv_x0_sos x y).1]
    ring
  rwa [hval] at hd

/-- Exact sum-of-squares identity for `∂g/∂x₂` (`autosam.tex:596`), together with the
`productDecomp` chain-rule SOS form. -/
theorem ex4ExactSqrt2Decomp_deriv_x1_sos (x y : Fin 2 → ℝ) :
    Real.sqrt 2 / 4 + (1 / 4 : ℝ) * y 0 + (1 / 4 : ℝ) * x 0 +
      (Real.sqrt 2 / 16) * y 0 ^ 2 + (Real.sqrt 2 / 16) * x 0 ^ 2 -
      (Real.sqrt 2 / 8) * x 1 * y 0 + (Real.sqrt 2 / 8) * x 0 * x 1 +
      (Real.sqrt 2 / 8) * x 1 ^ 2 =
      (Real.sqrt 2 / 4) * (1 + (x 0 + y 0) / (2 * Real.sqrt 2)) ^ 2 +
        (Real.sqrt 2 / 32) * (y 0 - x 0 - 2 * x 1) ^ 2 ∧
    (Real.sqrt 2 / 4) * (1 + (x 0 + y 0) / (2 * Real.sqrt 2)) ^ 2 +
        (Real.sqrt 2 / 32) * (y 0 - x 0 - 2 * x 1) ^ 2 =
      (x 0 + x 1 + Real.sqrt 2) ^ 2 / (8 * Real.sqrt 2) +
        (-y 0 + x 1 - Real.sqrt 2) ^ 2 / (8 * Real.sqrt 2) := by
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  constructor <;> · field_simp [hne]; ring_nf; simp only [sq_sqrt2]; ring

/-- Partial derivative `∂g/∂x₂` (`x 1`) of `ex4ExactSqrt2Decomp` expressed in exact SOS form
(`autosam.tex:596`). -/
theorem ex4ExactSqrt2Decomp_hasDerivAt_x1 (x y : Fin 2 → ℝ) :
    HasDerivAt (fun t => ex4ExactSqrt2Decomp (Function.update x 1 t) y)
      ((Real.sqrt 2 / 4) * (1 + (x 0 + y 0) / (2 * Real.sqrt 2)) ^ 2 +
        (Real.sqrt 2 / 32) * (y 0 - x 0 - 2 * x 1) ^ 2) (x 1) := by
  let c0 : ℝ :=
    -(Real.sqrt 2 / 4) * y 1 - (Real.sqrt 2 / 4) * y 0 +
      (Real.sqrt 2 / 4) * x 0 + (1 / 4 : ℝ) * y 0 * y 1 + (1 / 4 : ℝ) * x 0 * y 1 -
      (Real.sqrt 2 / 24) * y 1 ^ 3 - (Real.sqrt 2 / 16) * y 0 * y 1 ^ 2 -
      (Real.sqrt 2 / 16) * y 0 ^ 2 * y 1 - (Real.sqrt 2 / 24) * y 0 ^ 3 +
      (Real.sqrt 2 / 16) * x 0 * y 1 ^ 2 - (Real.sqrt 2 / 16) * x 0 ^ 2 * y 1 +
      (Real.sqrt 2 / 24) * x 0 ^ 3
  have hfun : (fun t : ℝ => ex4ExactSqrt2Decomp (Function.update x 1 t) y) =
      fun t : ℝ =>
        c0 +
        (Real.sqrt 2 / 4 + (1 / 4 : ℝ) * y 0 + (1 / 4 : ℝ) * x 0 +
          (Real.sqrt 2 / 16) * y 0 ^ 2 + (Real.sqrt 2 / 16) * x 0 ^ 2) * t +
        ((Real.sqrt 2 / 16) * (x 0 - y 0)) * t ^ 2 +
        (Real.sqrt 2 / 24) * t ^ 3 := by
    ext t
    rw [ex4ExactSqrt2Decomp_eq]
    have h0 : Function.update x 1 t 0 = x 0 := Function.update_of_ne (by decide) t x
    have h1 : Function.update x 1 t 1 = t := Function.update_self 1 t x
    rw [h0, h1]
    dsimp only [c0]
    ring
  rw [hfun]
  have hd := hasDerivAt_cubic c0
    (Real.sqrt 2 / 4 + (1 / 4 : ℝ) * y 0 + (1 / 4 : ℝ) * x 0 +
      (Real.sqrt 2 / 16) * y 0 ^ 2 + (Real.sqrt 2 / 16) * x 0 ^ 2)
    ((Real.sqrt 2 / 16) * (x 0 - y 0)) (Real.sqrt 2 / 24) (x 1)
  have hval :
      (Real.sqrt 2 / 4 + (1 / 4 : ℝ) * y 0 + (1 / 4 : ℝ) * x 0 +
          (Real.sqrt 2 / 16) * y 0 ^ 2 + (Real.sqrt 2 / 16) * x 0 ^ 2) +
        2 * ((Real.sqrt 2 / 16) * (x 0 - y 0)) * x 1 + 3 * (Real.sqrt 2 / 24) * x 1 ^ 2 =
        (Real.sqrt 2 / 4) * (1 + (x 0 + y 0) / (2 * Real.sqrt 2)) ^ 2 +
          (Real.sqrt 2 / 32) * (y 0 - x 0 - 2 * x 1) ^ 2 := by
    rw [← (ex4ExactSqrt2Decomp_deriv_x1_sos x y).1]
    ring
  rwa [hval] at hd

/-- Exact corrected negated sum-of-squares identity for `∂g/∂y₁` (`autosam.tex:600`), repairing
`0.2102 x₁` to `0.2102 x₂` inside the second squared term, together with the `productDecomp`
chain-rule SOS form. -/
theorem ex4ExactSqrt2Decomp_deriv_y0_sos (x y : Fin 2 → ℝ) :
    -(Real.sqrt 2 / 4) + (1 / 4 : ℝ) * y 1 + (1 / 4 : ℝ) * x 1 -
      (Real.sqrt 2 / 16) * y 1 ^ 2 - (Real.sqrt 2 / 16) * x 1 ^ 2 -
      (Real.sqrt 2 / 8) * y 0 * y 1 + (Real.sqrt 2 / 8) * x 1 * y 0 -
      (Real.sqrt 2 / 8) * y 0 ^ 2 =
      -((Real.sqrt 2 / 4) * (1 - (x 1 + y 1) / (2 * Real.sqrt 2)) ^ 2 +
        (Real.sqrt 2 / 32) * (y 1 - x 1 + 2 * y 0) ^ 2) ∧
    -((Real.sqrt 2 / 4) * (1 - (x 1 + y 1) / (2 * Real.sqrt 2)) ^ 2 +
        (Real.sqrt 2 / 32) * (y 1 - x 1 + 2 * y 0) ^ 2) =
      -((y 0 + y 1 - Real.sqrt 2) ^ 2 / (8 * Real.sqrt 2) +
        (-y 0 + x 1 - Real.sqrt 2) ^ 2 / (8 * Real.sqrt 2)) := by
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  constructor <;> · field_simp [hne]; ring_nf; simp only [sq_sqrt2]; ring

/-- Partial derivative `∂g/∂y₁` (`y 0`) of `ex4ExactSqrt2Decomp` expressed in exact corrected
negated-SOS form (`autosam.tex:600`). -/
theorem ex4ExactSqrt2Decomp_hasDerivAt_y0 (x y : Fin 2 → ℝ) :
    HasDerivAt (fun t => ex4ExactSqrt2Decomp x (Function.update y 0 t))
      (-((Real.sqrt 2 / 4) * (1 - (x 1 + y 1) / (2 * Real.sqrt 2)) ^ 2 +
        (Real.sqrt 2 / 32) * (y 1 - x 1 + 2 * y 0) ^ 2)) (y 0) := by
  let c0 : ℝ :=
    -(Real.sqrt 2 / 4) * y 1 + (Real.sqrt 2 / 4) * x 1 + (Real.sqrt 2 / 4) * x 0 +
      (1 / 4 : ℝ) * x 0 * y 1 + (1 / 4 : ℝ) * x 0 * x 1 -
      (Real.sqrt 2 / 24) * y 1 ^ 3 + (Real.sqrt 2 / 24) * x 1 ^ 3 +
      (Real.sqrt 2 / 16) * x 0 * y 1 ^ 2 + (Real.sqrt 2 / 16) * x 0 * x 1 ^ 2 -
      (Real.sqrt 2 / 16) * x 0 ^ 2 * y 1 + (Real.sqrt 2 / 16) * x 0 ^ 2 * x 1 +
      (Real.sqrt 2 / 24) * x 0 ^ 3
  have hfun : (fun t : ℝ => ex4ExactSqrt2Decomp x (Function.update y 0 t)) =
      fun t : ℝ =>
        c0 +
        (-(Real.sqrt 2 / 4) + (1 / 4 : ℝ) * y 1 + (1 / 4 : ℝ) * x 1 -
          (Real.sqrt 2 / 16) * y 1 ^ 2 - (Real.sqrt 2 / 16) * x 1 ^ 2) * t +
        ((Real.sqrt 2 / 16) * (x 1 - y 1)) * t ^ 2 +
        (-(Real.sqrt 2 / 24)) * t ^ 3 := by
    ext t
    rw [ex4ExactSqrt2Decomp_eq]
    have h0 : Function.update y 0 t 0 = t := Function.update_self 0 t y
    have h1 : Function.update y 0 t 1 = y 1 := Function.update_of_ne (by decide) t y
    rw [h0, h1]
    dsimp only [c0]
    ring
  rw [hfun]
  have hd := hasDerivAt_cubic c0
    (-(Real.sqrt 2 / 4) + (1 / 4 : ℝ) * y 1 + (1 / 4 : ℝ) * x 1 -
      (Real.sqrt 2 / 16) * y 1 ^ 2 - (Real.sqrt 2 / 16) * x 1 ^ 2)
    ((Real.sqrt 2 / 16) * (x 1 - y 1)) (-(Real.sqrt 2 / 24)) (y 0)
  have hval :
      (-(Real.sqrt 2 / 4) + (1 / 4 : ℝ) * y 1 + (1 / 4 : ℝ) * x 1 -
          (Real.sqrt 2 / 16) * y 1 ^ 2 - (Real.sqrt 2 / 16) * x 1 ^ 2) +
        2 * ((Real.sqrt 2 / 16) * (x 1 - y 1)) * y 0 + 3 * (-(Real.sqrt 2 / 24)) * y 0 ^ 2 =
        -((Real.sqrt 2 / 4) * (1 - (x 1 + y 1) / (2 * Real.sqrt 2)) ^ 2 +
          (Real.sqrt 2 / 32) * (y 1 - x 1 + 2 * y 0) ^ 2) := by
    rw [← (ex4ExactSqrt2Decomp_deriv_y0_sos x y).1]
    ring
  rwa [hval] at hd

/-- Exact corrected negated sum-of-squares identity for `∂g/∂y₂` (`autosam.tex:601`), repairing
`0.4204 y₂ - 0.2102 y₂ + 0.2102₁ x₁` to `0.4204 y₂ + 0.2102 y₁ - 0.2102 x₁`, together with the
`productDecomp` chain-rule SOS form. -/
theorem ex4ExactSqrt2Decomp_deriv_y1_sos (x y : Fin 2 → ℝ) :
    -(Real.sqrt 2 / 4) + (1 / 4 : ℝ) * y 0 + (1 / 4 : ℝ) * x 0 -
      (Real.sqrt 2 / 16) * y 0 ^ 2 - (Real.sqrt 2 / 16) * x 0 ^ 2 -
      (Real.sqrt 2 / 8) * y 0 * y 1 + (Real.sqrt 2 / 8) * x 0 * y 1 -
      (Real.sqrt 2 / 8) * y 1 ^ 2 =
      -((Real.sqrt 2 / 4) * (1 - (x 0 + y 0) / (2 * Real.sqrt 2)) ^ 2 +
        (Real.sqrt 2 / 32) * (y 0 - x 0 + 2 * y 1) ^ 2) ∧
    -((Real.sqrt 2 / 4) * (1 - (x 0 + y 0) / (2 * Real.sqrt 2)) ^ 2 +
        (Real.sqrt 2 / 32) * (y 0 - x 0 + 2 * y 1) ^ 2) =
      -((y 0 + y 1 - Real.sqrt 2) ^ 2 / (8 * Real.sqrt 2) +
        (-x 0 + y 1 + Real.sqrt 2) ^ 2 / (8 * Real.sqrt 2)) := by
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  constructor <;> · field_simp [hne]; ring_nf; simp only [sq_sqrt2]; ring

/-- Partial derivative `∂g/∂y₂` (`y 1`) of `ex4ExactSqrt2Decomp` expressed in exact corrected
negated-SOS form (`autosam.tex:601`). -/
theorem ex4ExactSqrt2Decomp_hasDerivAt_y1 (x y : Fin 2 → ℝ) :
    HasDerivAt (fun t => ex4ExactSqrt2Decomp x (Function.update y 1 t))
      (-((Real.sqrt 2 / 4) * (1 - (x 0 + y 0) / (2 * Real.sqrt 2)) ^ 2 +
        (Real.sqrt 2 / 32) * (y 0 - x 0 + 2 * y 1) ^ 2)) (y 1) := by
  let c0 : ℝ :=
    -(Real.sqrt 2 / 4) * y 0 + (Real.sqrt 2 / 4) * x 1 + (Real.sqrt 2 / 4) * x 0 +
      (1 / 4 : ℝ) * x 1 * y 0 + (1 / 4 : ℝ) * x 0 * x 1 -
      (Real.sqrt 2 / 24) * y 0 ^ 3 + (Real.sqrt 2 / 16) * x 1 * y 0 ^ 2 -
      (Real.sqrt 2 / 16) * x 1 ^ 2 * y 0 + (Real.sqrt 2 / 24) * x 1 ^ 3 +
      (Real.sqrt 2 / 16) * x 0 * x 1 ^ 2 + (Real.sqrt 2 / 16) * x 0 ^ 2 * x 1 +
      (Real.sqrt 2 / 24) * x 0 ^ 3
  have hfun : (fun t : ℝ => ex4ExactSqrt2Decomp x (Function.update y 1 t)) =
      fun t : ℝ =>
        c0 +
        (-(Real.sqrt 2 / 4) + (1 / 4 : ℝ) * y 0 + (1 / 4 : ℝ) * x 0 -
          (Real.sqrt 2 / 16) * y 0 ^ 2 - (Real.sqrt 2 / 16) * x 0 ^ 2) * t +
        ((Real.sqrt 2 / 16) * (x 0 - y 0)) * t ^ 2 +
        (-(Real.sqrt 2 / 24)) * t ^ 3 := by
    ext t
    rw [ex4ExactSqrt2Decomp_eq]
    have h0 : Function.update y 1 t 0 = y 0 := Function.update_of_ne (by decide) t y
    have h1 : Function.update y 1 t 1 = t := Function.update_self 1 t y
    rw [h0, h1]
    dsimp only [c0]
    ring
  rw [hfun]
  have hd := hasDerivAt_cubic c0
    (-(Real.sqrt 2 / 4) + (1 / 4 : ℝ) * y 0 + (1 / 4 : ℝ) * x 0 -
      (Real.sqrt 2 / 16) * y 0 ^ 2 - (Real.sqrt 2 / 16) * x 0 ^ 2)
    ((Real.sqrt 2 / 16) * (x 0 - y 0)) (-(Real.sqrt 2 / 24)) (y 1)
  have hval :
      (-(Real.sqrt 2 / 4) + (1 / 4 : ℝ) * y 0 + (1 / 4 : ℝ) * x 0 -
          (Real.sqrt 2 / 16) * y 0 ^ 2 - (Real.sqrt 2 / 16) * x 0 ^ 2) +
        2 * ((Real.sqrt 2 / 16) * (x 0 - y 0)) * y 1 + 3 * (-(Real.sqrt 2 / 24)) * y 1 ^ 2 =
        -((Real.sqrt 2 / 4) * (1 - (x 0 + y 0) / (2 * Real.sqrt 2)) ^ 2 +
          (Real.sqrt 2 / 32) * (y 0 - x 0 + 2 * y 1) ^ 2) := by
    rw [← (ex4ExactSqrt2Decomp_deriv_y1_sos x y).1]
    ring
  rwa [hval] at hd

/-! ### Literal Printed Eq. `\eqref{e:multivar}` (`autosam.tex:580-585`) -/

/-- Literal printed polynomial `g_m(x, y)` from `\label{e:multivar}` (`autosam.tex:580-585`),
with exact rational coefficients matching every printed decimal literal, including the
`0.058934 x₁³` coefficient in place of `0.05893 x₁³`. -/
noncomputable def ex4PrintedMultivarDecomp (x y : Fin 2 → ℝ) : ℝ :=
  -(3536 / 10000 : ℝ) * y 1 - (3536 / 10000 : ℝ) * y 0 +
    (3536 / 10000 : ℝ) * x 1 + (3536 / 10000 : ℝ) * x 0 +
    (1 / 4 : ℝ) * y 0 * y 1 + (1 / 4 : ℝ) * x 1 * y 0 +
    (1 / 4 : ℝ) * x 0 * y 1 + (1 / 4 : ℝ) * x 0 * x 1 -
    (5893 / 100000 : ℝ) * y 1 ^ 3 - (8839 / 100000 : ℝ) * y 0 * y 1 ^ 2 -
    (8839 / 100000 : ℝ) * y 0 ^ 2 * y 1 - (5893 / 100000 : ℝ) * y 0 ^ 3 +
    (8839 / 100000 : ℝ) * x 1 * y 0 ^ 2 - (8839 / 100000 : ℝ) * x 1 ^ 2 * y 0 +
    (5893 / 100000 : ℝ) * x 1 ^ 3 +
    (8839 / 100000 : ℝ) * x 0 * y 1 ^ 2 + (8839 / 100000 : ℝ) * x 0 * x 1 ^ 2 -
    (8839 / 100000 : ℝ) * x 0 ^ 2 * y 1 + (8839 / 100000 : ℝ) * x 0 ^ 2 * x 1 +
    (58934 / 1000000 : ℝ) * x 0 ^ 3

/-- Definitional unfolding of `ex4PrintedMultivarDecomp`. -/
theorem ex4PrintedMultivarDecomp_def (x y : Fin 2 → ℝ) :
    ex4PrintedMultivarDecomp x y =
      -(3536 / 10000 : ℝ) * y 1 - (3536 / 10000 : ℝ) * y 0 +
      (3536 / 10000 : ℝ) * x 1 + (3536 / 10000 : ℝ) * x 0 +
      (1 / 4 : ℝ) * y 0 * y 1 + (1 / 4 : ℝ) * x 1 * y 0 +
      (1 / 4 : ℝ) * x 0 * y 1 + (1 / 4 : ℝ) * x 0 * x 1 -
      (5893 / 100000 : ℝ) * y 1 ^ 3 - (8839 / 100000 : ℝ) * y 0 * y 1 ^ 2 -
      (8839 / 100000 : ℝ) * y 0 ^ 2 * y 1 - (5893 / 100000 : ℝ) * y 0 ^ 3 +
      (8839 / 100000 : ℝ) * x 1 * y 0 ^ 2 - (8839 / 100000 : ℝ) * x 1 ^ 2 * y 0 +
      (5893 / 100000 : ℝ) * x 1 ^ 3 +
      (8839 / 100000 : ℝ) * x 0 * y 1 ^ 2 + (8839 / 100000 : ℝ) * x 0 * x 1 ^ 2 -
      (8839 / 100000 : ℝ) * x 0 ^ 2 * y 1 + (8839 / 100000 : ℝ) * x 0 ^ 2 * x 1 +
      (58934 / 1000000 : ℝ) * x 0 ^ 3 := by rfl

/-- Exact diagonal evaluation of `ex4PrintedMultivarDecomp`:
`g_m(x, x) = x₀ x₁ + (1 / 250000) x₀ ^ 3`. -/
theorem ex4PrintedMultivarDecomp_diag (x : Fin 2 → ℝ) :
    ex4PrintedMultivarDecomp x x = x 0 * x 1 + (1 / 250000 : ℝ) * x 0 ^ 3 := by
  rw [ex4PrintedMultivarDecomp_def]
  ring

/-- The literal printed expression `\eqref{e:multivar}` (`autosam.tex:580-585`) is not a mixed
monotone decomposition function for `p_m(x) = x₁ x₂`: the coefficient `0.058934` on `x₁³`
(vs. `-0.05893` on `y₁³`) leaves a diagonal residual `(1 / 250000) x₀³`, failing condition (1) at
`x = ![1, 0]`. -/
theorem not_isMixedMonotoneDecomp_ex4PrintedMultivar :
    ¬ IsMixedMonotoneDecomp (Set.univ : Set (Fin 2 → ℝ))
      (fun x => MvPolynomial.eval x ex4MultivarPoly) ex4PrintedMultivarDecomp := by
  intro h
  have hdiag := ((isMixedMonotoneDecomp_iff _ _ _).mp h).1 ![1, 0] (mem_univ _)
  rw [ex4PrintedMultivarDecomp_diag, eval_ex4MultivarPoly] at hdiag
  norm_num at hdiag

/-- Condition (2) of Definition 1 holds globally on `ℝ²` for the literal printed expression
`ex4PrintedMultivarDecomp` (`autosam.tex:580-585`), certified by exact rational sum-of-squares
decompositions of its partial derivatives in `x₀` and `x₁`. -/
theorem ex4PrintedMultivar_monotone_fst {x₁ x₂ y : Fin 2 → ℝ} (hx : x₂ ≤ x₁) :
    ex4PrintedMultivarDecomp x₂ y ≤ ex4PrintedMultivarDecomp x₁ y := by
  have hmono0 : Monotone (fun t : ℝ => ex4PrintedMultivarDecomp ![t, x₂ 1] y) := by
    have hfun : (fun t : ℝ => ex4PrintedMultivarDecomp ![t, x₂ 1] y) =
        fun t : ℝ =>
          (-(3536 / 10000 : ℝ) * y 1 - (3536 / 10000 : ℝ) * y 0 +
            (3536 / 10000 : ℝ) * x₂ 1 + (1 / 4 : ℝ) * y 0 * y 1 +
            (1 / 4 : ℝ) * x₂ 1 * y 0 - (5893 / 100000 : ℝ) * y 1 ^ 3 -
            (8839 / 100000 : ℝ) * y 0 * y 1 ^ 2 - (8839 / 100000 : ℝ) * y 0 ^ 2 * y 1 -
            (5893 / 100000 : ℝ) * y 0 ^ 3 + (8839 / 100000 : ℝ) * x₂ 1 * y 0 ^ 2 -
            (8839 / 100000 : ℝ) * x₂ 1 ^ 2 * y 0 + (5893 / 100000 : ℝ) * x₂ 1 ^ 3) +
          ((3536 / 10000 : ℝ) + (1 / 4 : ℝ) * (x₂ 1 + y 1) +
            (8839 / 100000 : ℝ) * (x₂ 1 ^ 2 + y 1 ^ 2)) * t +
          ((8839 / 100000 : ℝ) * (x₂ 1 - y 1)) * t ^ 2 +
          (58934 / 1000000 : ℝ) * t ^ 3 := by
      ext t
      rw [ex4PrintedMultivarDecomp_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hfun]
    refine monotone_cubic _ _ _ _ fun t => ?_
    have hsos :
        ((3536 / 10000 : ℝ) + (1 / 4 : ℝ) * (x₂ 1 + y 1) +
            (8839 / 100000 : ℝ) * (x₂ 1 ^ 2 + y 1 ^ 2)) +
          2 * ((8839 / 100000 : ℝ) * (x₂ 1 - y 1)) * t +
          3 * (58934 / 1000000 : ℝ) * t ^ 2 =
          (8839 / 200000 : ℝ) * (x₂ 1 + y 1 + 25000 / 8839) ^ 2 +
          (8839 / 200000 : ℝ) * (y 1 - x₂ 1 - 2 * t) ^ 2 +
          (11 / 500000 : ℝ) * t ^ 2 + (294 / 5524375 : ℝ) := by ring
    rw [hsos]
    positivity
  have hmono1 : Monotone (fun t : ℝ => ex4PrintedMultivarDecomp ![x₁ 0, t] y) := by
    have hfun : (fun t : ℝ => ex4PrintedMultivarDecomp ![x₁ 0, t] y) =
        fun t : ℝ =>
          (-(3536 / 10000 : ℝ) * y 1 - (3536 / 10000 : ℝ) * y 0 +
            (3536 / 10000 : ℝ) * x₁ 0 + (1 / 4 : ℝ) * y 0 * y 1 +
            (1 / 4 : ℝ) * x₁ 0 * y 1 - (5893 / 100000 : ℝ) * y 1 ^ 3 -
            (8839 / 100000 : ℝ) * y 0 * y 1 ^ 2 - (8839 / 100000 : ℝ) * y 0 ^ 2 * y 1 -
            (5893 / 100000 : ℝ) * y 0 ^ 3 + (8839 / 100000 : ℝ) * x₁ 0 * y 1 ^ 2 -
            (8839 / 100000 : ℝ) * x₁ 0 ^ 2 * y 1 + (58934 / 1000000 : ℝ) * x₁ 0 ^ 3) +
          ((3536 / 10000 : ℝ) + (1 / 4 : ℝ) * (x₁ 0 + y 0) +
            (8839 / 100000 : ℝ) * (x₁ 0 ^ 2 + y 0 ^ 2)) * t +
          ((8839 / 100000 : ℝ) * (x₁ 0 - y 0)) * t ^ 2 +
          (5893 / 100000 : ℝ) * t ^ 3 := by
      ext t
      rw [ex4PrintedMultivarDecomp_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hfun]
    refine monotone_cubic _ _ _ _ fun t => ?_
    have hsos :
        ((3536 / 10000 : ℝ) + (1 / 4 : ℝ) * (x₁ 0 + y 0) +
            (8839 / 100000 : ℝ) * (x₁ 0 ^ 2 + y 0 ^ 2)) +
          2 * ((8839 / 100000 : ℝ) * (x₁ 0 - y 0)) * t +
          3 * (5893 / 100000 : ℝ) * t ^ 2 =
          (8839 / 200000 : ℝ) * (x₁ 0 + y 0 + 25000 / 8839) ^ 2 +
          (8839 / 200000 : ℝ) * (y 0 - x₁ 0 - 2 * t) ^ 2 +
          (1 / 100000 : ℝ) * t ^ 2 + (294 / 5524375 : ℝ) := by ring
    rw [hsos]
    positivity
  have hstep0 := hmono0 (hx 0)
  have hstep1 := hmono1 (hx 1)
  dsimp only at hstep0 hstep1
  rw [fin2_eta] at hstep0 hstep1
  exact le_trans hstep0 hstep1

/-- Condition (3) of Definition 1 holds globally on `ℝ²` for the literal printed expression
`ex4PrintedMultivarDecomp` (`autosam.tex:580-585`), certified by exact rational sum-of-squares
decompositions of the negations of its partial derivatives in `y₀` and `y₁`. -/
theorem ex4PrintedMultivar_antitone_snd {x y₁ y₂ : Fin 2 → ℝ} (hy : y₂ ≤ y₁) :
    ex4PrintedMultivarDecomp x y₁ ≤ ex4PrintedMultivarDecomp x y₂ := by
  have hanti0 : Antitone (fun t : ℝ => ex4PrintedMultivarDecomp x ![t, y₂ 1]) := by
    have hfun : (fun t : ℝ => ex4PrintedMultivarDecomp x ![t, y₂ 1]) =
        fun t : ℝ =>
          (-(3536 / 10000 : ℝ) * y₂ 1 + (3536 / 10000 : ℝ) * x 1 +
            (3536 / 10000 : ℝ) * x 0 + (1 / 4 : ℝ) * x 0 * y₂ 1 +
            (1 / 4 : ℝ) * x 0 * x 1 - (5893 / 100000 : ℝ) * y₂ 1 ^ 3 +
            (5893 / 100000 : ℝ) * x 1 ^ 3 + (8839 / 100000 : ℝ) * x 0 * y₂ 1 ^ 2 +
            (8839 / 100000 : ℝ) * x 0 * x 1 ^ 2 - (8839 / 100000 : ℝ) * x 0 ^ 2 * y₂ 1 +
            (8839 / 100000 : ℝ) * x 0 ^ 2 * x 1 + (58934 / 1000000 : ℝ) * x 0 ^ 3) +
          (-(3536 / 10000 : ℝ) + (1 / 4 : ℝ) * (x 1 + y₂ 1) -
            (8839 / 100000 : ℝ) * (x 1 ^ 2 + y₂ 1 ^ 2)) * t +
          ((8839 / 100000 : ℝ) * (x 1 - y₂ 1)) * t ^ 2 +
          (-(5893 / 100000 : ℝ)) * t ^ 3 := by
      ext t
      rw [ex4PrintedMultivarDecomp_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hfun]
    refine antitone_cubic _ _ _ _ fun t => ?_
    have hsos :
        (-(3536 / 10000 : ℝ) + (1 / 4 : ℝ) * (x 1 + y₂ 1) -
            (8839 / 100000 : ℝ) * (x 1 ^ 2 + y₂ 1 ^ 2)) +
          2 * ((8839 / 100000 : ℝ) * (x 1 - y₂ 1)) * t +
          3 * (-(5893 / 100000 : ℝ)) * t ^ 2 =
          -((8839 / 200000 : ℝ) * (x 1 + y₂ 1 - 25000 / 8839) ^ 2 +
            (8839 / 200000 : ℝ) * (y₂ 1 - x 1 + 2 * t) ^ 2 +
            (1 / 100000 : ℝ) * t ^ 2 + (294 / 5524375 : ℝ)) := by ring
    rw [hsos]
    linarith [show (0 : ℝ) ≤ (8839 / 200000 : ℝ) * (x 1 + y₂ 1 - 25000 / 8839) ^ 2 +
      (8839 / 200000 : ℝ) * (y₂ 1 - x 1 + 2 * t) ^ 2 +
      (1 / 100000 : ℝ) * t ^ 2 + (294 / 5524375 : ℝ) by positivity]
  have hanti1 : Antitone (fun t : ℝ => ex4PrintedMultivarDecomp x ![y₁ 0, t]) := by
    have hfun : (fun t : ℝ => ex4PrintedMultivarDecomp x ![y₁ 0, t]) =
        fun t : ℝ =>
          (-(3536 / 10000 : ℝ) * y₁ 0 + (3536 / 10000 : ℝ) * x 1 +
            (3536 / 10000 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1 * y₁ 0 +
            (1 / 4 : ℝ) * x 0 * x 1 - (5893 / 100000 : ℝ) * y₁ 0 ^ 3 +
            (8839 / 100000 : ℝ) * x 1 * y₁ 0 ^ 2 - (8839 / 100000 : ℝ) * x 1 ^ 2 * y₁ 0 +
            (5893 / 100000 : ℝ) * x 1 ^ 3 + (8839 / 100000 : ℝ) * x 0 * x 1 ^ 2 +
            (8839 / 100000 : ℝ) * x 0 ^ 2 * x 1 + (58934 / 1000000 : ℝ) * x 0 ^ 3) +
          (-(3536 / 10000 : ℝ) + (1 / 4 : ℝ) * (x 0 + y₁ 0) -
            (8839 / 100000 : ℝ) * (x 0 ^ 2 + y₁ 0 ^ 2)) * t +
          ((8839 / 100000 : ℝ) * (x 0 - y₁ 0)) * t ^ 2 +
          (-(5893 / 100000 : ℝ)) * t ^ 3 := by
      ext t
      rw [ex4PrintedMultivarDecomp_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hfun]
    refine antitone_cubic _ _ _ _ fun t => ?_
    have hsos :
        (-(3536 / 10000 : ℝ) + (1 / 4 : ℝ) * (x 0 + y₁ 0) -
            (8839 / 100000 : ℝ) * (x 0 ^ 2 + y₁ 0 ^ 2)) +
          2 * ((8839 / 100000 : ℝ) * (x 0 - y₁ 0)) * t +
          3 * (-(5893 / 100000 : ℝ)) * t ^ 2 =
          -((8839 / 200000 : ℝ) * (x 0 + y₁ 0 - 25000 / 8839) ^ 2 +
            (8839 / 200000 : ℝ) * (y₁ 0 - x 0 + 2 * t) ^ 2 +
            (1 / 100000 : ℝ) * t ^ 2 + (294 / 5524375 : ℝ)) := by ring
    rw [hsos]
    linarith [show (0 : ℝ) ≤ (8839 / 200000 : ℝ) * (x 0 + y₁ 0 - 25000 / 8839) ^ 2 +
      (8839 / 200000 : ℝ) * (y₁ 0 - x 0 + 2 * t) ^ 2 +
      (1 / 100000 : ℝ) * t ^ 2 + (294 / 5524375 : ℝ) by positivity]
  have hstep0 := hanti0 (hy 0)
  have hstep1 := hanti1 (hy 1)
  dsimp only at hstep0 hstep1
  rw [fin2_eta] at hstep0 hstep1
  exact le_trans hstep1 hstep0

end

end Papers.arxiv_2312_15517
