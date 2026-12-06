module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boumediene Hamzi, Marcus Hutter, Houman
   Owhadi, "Bridging Algorithmic Information Theory and Machine Learning: A New Approach to
   Kernel Learning", arXiv:2311.12624 (v1), https://arxiv.org/abs/2311.12624, DOI:
   https://doi.org/10.13140/RG.2.2.36344.01285 10.1016/j.physd.2024.134153. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Appendix A Kernel Examples (`arXiv:2311.12624v1`, Examples 1–5)

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
Examples (1)–(5) listed in Appendix A of Boumediene Hamzi, Marcus Hutter, and Houman Owhadi,
*"Bridging Algorithmic Information Theory and Machine Learning: A New Approach to Kernel Learning"*
(`arXiv:2311.12624v1`, lines 474–479), establishing positive semidefiniteness and strict positive
definiteness (or failure thereof). Examples (6)–(7) and their counterexamples and repairs are
formalized in `Papers.arxiv_2311_12624.KernelExamplesRepairs`.

1. **Example (1) — Constant kernel** $K(x, y) = k$: positive semidefinite for $k \ge 0$ (in
   particular $k > 0$), and never strictly positive definite on any nontrivial domain or subset.
2. **Example (2) — Linear kernel** $K(x, y) = \langle x, y \rangle_{\mathbb{R}}$ on
   $\mathbb{R}^n$: positive semidefinite for all $n$, and never strictly positive definite when
   $n > 0$ (even on the compact unit ball $\overline{B}(0, 1)$, witnessed by $0$ and $e_0$).
3. **Example (3) — Polynomial kernel** $K(x, y) = (1 + \langle x, y \rangle_{\mathbb{R}})^d$ on
   $\mathbb{R}^n$: positive semidefinite for all $n, d \in \mathbb{N}$ (in particular $d \ge 1$).
4. **Example (5) — Gaussian kernel**
   $K(x, y) = \exp(-\|x - y\|_2^2 / \sigma^2)$ on $\mathbb{R}^n$: positive semidefinite for all
   $\sigma \in \mathbb{R}$, and strictly positive definite for all $\sigma \ne 0$ (proved via the
   characteristic function of an $n$-fold product of centered real Gaussian measures).
5. **Example (4) — Laplace kernel**
   $K(x, y) = \exp(-\|x - y\|_2 / \sigma)$ on $\mathbb{R}^n$: positive semidefinite and strictly
   positive definite for all $\sigma > 0$, deduced from the Gaussian kernel via the Gaussian
   scale-mixture integral identity
   $$\int_0^\infty \mathrm{e}^{-s^2 - a^2 / (4 s^2)}\,\mathrm{d}s
     = \frac{\sqrt{\pi}}{2}\,\mathrm{e}^{-a} \qquad (a \ge 0).$$

## Main declarations

* `Papers.arxiv_2311_12624.constKernel`, `posSemidef_constKernel`,
  `not_isStrictlyPosDef_constKernel`.
* `Papers.arxiv_2311_12624.linearKernel`, `posSemidef_linearKernel`,
  `not_isStrictlyPosDef_linearKernel`.
* `Papers.arxiv_2311_12624.polyKernel`, `posSemidef_polyKernel`.
* `Papers.arxiv_2311_12624.gaussianKernel`, `posSemidef_gaussianKernel`,
  `isStrictlyPosDef_gaussianKernel`.
* `Papers.arxiv_2311_12624.laplaceKernel`, `exp_neg_eq_integral_gaussian`,
  `posSemidef_laplaceKernel`, `isStrictlyPosDef_laplaceKernel`.

## Source correspondence

* `main_accepted_29032024_arxiv.tex`, Appendix A, lines 474–479:
  - Example (1) (line 475): `constKernel`
  - Example (2) (line 476): `linearKernel`
  - Example (3) (line 477): `polyKernel`
  - Example (4) (line 478): `laplaceKernel`
  - Example (5) (line 479): `gaussianKernel`
  - Examples (6)–(7) (lines 480–481): `Papers.arxiv_2311_12624.KernelExamplesRepairs`.

## Formalization Notes

None. (Examples (6)–(7) discrepancy notes and repairs reside in
`Papers.arxiv_2311_12624.KernelExamplesRepairs`.)
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2311_12624

/-! ### Constant kernel -/

section ConstantKernel

/-- Constant kernel: `constKernel k x y = k`. -/
@[expose, nolint defsWithUnderscore] def constKernel {X : Type*} (k : ℝ) (_ _ : X) : ℝ := k

/-- Definitional unfolding of `constKernel`. -/
theorem constKernel_def {X : Type*} (k : ℝ) :
    constKernel (X := X) k = fun _ _ ↦ k := rfl

/-- Pointwise evaluation formula for `constKernel`. -/
@[simp, grind =]
theorem constKernel_apply {X : Type*} (k : ℝ) (x y : X) :
    constKernel k x y = k := rfl

/-- For `0 ≤ k`, the constant kernel `constKernel k` is positive semidefinite on any type `X`. -/
theorem posSemidef_constKernel {X : Type*} {k : ℝ} (hk : 0 ≤ k) :
    Matrix.PosSemidef (constKernel (X := X) k) :=
  TauCeti.posSemidef_const_of_nonneg hk

/-- For `0 < k`, the constant kernel `constKernel k` is positive semidefinite on any type `X`. -/
theorem posSemidef_constKernel_of_pos {X : Type*} {k : ℝ} (hk : 0 < k) :
    Matrix.PosSemidef (constKernel (X := X) k) :=
  posSemidef_constKernel hk.le

/-- For `0 ≤ k`, the restriction of `constKernel k` to any subset `S ⊆ X` is positive
semidefinite. -/
theorem posSemidef_constKernel_on {X : Type*} (S : Set X) {k : ℝ} (hk : 0 ≤ k) :
    Matrix.PosSemidef (fun x y : S ↦ constKernel k x.1 y.1) :=
  (posSemidef_constKernel hk).submatrix Subtype.val

/-- On any nontrivial domain `X`, the constant kernel `constKernel k` is not strictly positive
definite. -/
theorem not_isStrictlyPosDef_constKernel {X : Type*} [Nontrivial X] (k : ℝ) :
    ¬ Matrix.IsStrictlyPosDef (constKernel (X := X) k) :=
  Matrix.not_isStrictlyPosDef_const k

/-- On any nontrivial subset `S ⊆ X`, the restriction of `constKernel k` is not strictly positive
definite. -/
theorem not_isStrictlyPosDef_constKernel_on {X : Type*} (S : Set X) [Nontrivial S] (k : ℝ) :
    ¬ Matrix.IsStrictlyPosDef (fun x y : S ↦ constKernel k x.1 y.1) :=
  Matrix.not_isStrictlyPosDef_const k

end ConstantKernel

/-! ### Linear kernel -/

section LinearKernel

/-- Linear kernel: `linearKernel x y = ⟪x, y⟫_ℝ` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def linearKernel {n : ℕ}
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪x, y⟫_ℝ

/-- Definitional unfolding of `linearKernel`. -/
theorem linearKernel_def {n : ℕ} :
    linearKernel (n := n) = fun x y : EuclideanSpace ℝ (Fin n) ↦ ⟪x, y⟫_ℝ := rfl

/-- Pointwise evaluation formula for `linearKernel`. -/
@[simp, grind =]
theorem linearKernel_apply {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    linearKernel x y = ⟪x, y⟫_ℝ := rfl

/-- The linear kernel `linearKernel` is positive semidefinite on `EuclideanSpace ℝ (Fin n)`. -/
theorem posSemidef_linearKernel (n : ℕ) :
    Matrix.PosSemidef (linearKernel (n := n)) :=
  TauCeti.posSemidef_gram ℝ (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

/-- The restriction of `linearKernel` to any subset `S ⊆ EuclideanSpace ℝ (Fin n)` is positive
semidefinite. -/
theorem posSemidef_linearKernel_on {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    Matrix.PosSemidef (fun x y : S ↦ linearKernel x.1 y.1) :=
  (posSemidef_linearKernel n).submatrix Subtype.val

/-- For `0 < n`, `linearKernel` is not strictly positive definite on `EuclideanSpace ℝ (Fin n)`,
witnessed by `0` and the first standard basis vector `e₀`. -/
theorem not_isStrictlyPosDef_linearKernel {n : ℕ} (hn : 0 < n) :
    ¬ Matrix.IsStrictlyPosDef (linearKernel (n := n)) := by
  intro h
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hne : (0 : EuclideanSpace ℝ (Fin n)) ≠ e₀ := fun heq ↦ by
    have h0 : (0 : ℝ) = e₀ ⟨0, hn⟩ :=
      congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) heq
    simp [e₀] at h0
  let x : Fin 2 → EuclideanSpace ℝ (Fin n) := ![0, e₀]
  have hx : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hne | exact absurd hij.symm hne
  have hc : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hpos := (Matrix.isStrictlyPosDef_iff_sum_pos.mp h).2 2 x hx ![1, 0] hc
  simp [x, Fin.sum_univ_two] at hpos

/-- For `0 < n`, the restriction of `linearKernel` to the compact unit ball
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1` is not strictly positive definite. -/
theorem not_isStrictlyPosDef_linearKernel_on_closedBall {n : ℕ} (hn : 0 < n) :
    ¬ Matrix.IsStrictlyPosDef
      (fun x y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ linearKernel x.1 y.1) := by
  intro h
  let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ S := Metric.mem_closedBall_self zero_le_one
  have he₀_mem : e₀ ∈ S := by rw [Metric.mem_closedBall, dist_zero_right]; simp [e₀]
  have hne : (⟨0, h0_mem⟩ : S) ≠ ⟨e₀, he₀_mem⟩ := fun heq ↦ by
    have h0 : (0 : ℝ) = e₀ ⟨0, hn⟩ := congrArg (fun v : S ↦ v.1 ⟨0, hn⟩) heq
    simp [e₀] at h0
  let x : Fin 2 → S := ![⟨0, h0_mem⟩, ⟨e₀, he₀_mem⟩]
  have hx : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hne | exact absurd hij.symm hne
  have hc : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hpos := (Matrix.isStrictlyPosDef_iff_sum_pos.mp h).2 2 x hx ![1, 0] hc
  simp [x, Fin.sum_univ_two] at hpos

end LinearKernel

/-! ### Polynomial kernel -/

section PolynomialKernel

/-- Polynomial kernel: `polyKernel d x y = (1 + ⟪x, y⟫_ℝ) ^ d` on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def polyKernel {n : ℕ} (d : ℕ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 + ⟪x, y⟫_ℝ) ^ d

/-- Definitional unfolding of `polyKernel`. -/
theorem polyKernel_def {n : ℕ} (d : ℕ) :
    polyKernel (n := n) d = fun x y : EuclideanSpace ℝ (Fin n) ↦ (1 + ⟪x, y⟫_ℝ) ^ d := rfl

/-- Pointwise evaluation formula for `polyKernel`. -/
@[simp, grind =]
theorem polyKernel_apply {n : ℕ} (d : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    polyKernel d x y = (1 + ⟪x, y⟫_ℝ) ^ d := rfl

/-- For every `n, d : ℕ` (including `1 ≤ d`), `polyKernel d` is positive semidefinite on
`EuclideanSpace ℝ (Fin n)`. -/
theorem posSemidef_polyKernel (n d : ℕ) :
    Matrix.PosSemidef (polyKernel (n := n) d) := by
  have heq : polyKernel (n := n) d = RKHS.polyKernel 1 1 d := by ext x y; simp [add_comm]
  exact heq ▸ RKHS.posSemidef_polyKernel zero_le_one zero_le_one d

/-- The restriction of `polyKernel d` to any subset `S ⊆ EuclideanSpace ℝ (Fin n)` is positive
semidefinite. -/
theorem posSemidef_polyKernel_on {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (d : ℕ) :
    Matrix.PosSemidef (fun x y : S ↦ polyKernel d x.1 y.1) :=
  (posSemidef_polyKernel n d).submatrix Subtype.val

end PolynomialKernel

/-! ### Gaussian kernel -/

section GaussianKernel

/-- Gaussian kernel: `gaussianKernel σ x y = Real.exp (- ‖x - y‖ ^ 2 / σ ^ 2)` on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def gaussianKernel {n : ℕ} (σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (- ‖x - y‖ ^ 2 / σ ^ 2)

/-- Definitional unfolding of `gaussianKernel`. -/
theorem gaussianKernel_def {n : ℕ} (σ : ℝ) :
    gaussianKernel (n := n) σ =
      fun x y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (- ‖x - y‖ ^ 2 / σ ^ 2) := rfl

/-- Pointwise evaluation formula for `gaussianKernel`. -/
@[simp, grind =]
theorem gaussianKernel_apply {n : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    gaussianKernel σ x y = Real.exp (- ‖x - y‖ ^ 2 / σ ^ 2) := rfl

private lemma neg_norm_sub_sq_div_eq {n : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    - ‖x - y‖ ^ 2 / σ ^ 2 =
      - ‖x‖ ^ 2 / σ ^ 2 + 2 * ⟪σ⁻¹ • x, σ⁻¹ • y⟫_ℝ + - ‖y‖ ^ 2 / σ ^ 2 := by
  rw [norm_sub_sq_real x y, real_inner_smul_left, real_inner_smul_right]
  have hinv : σ⁻¹ * (σ⁻¹ * ⟪x, y⟫_ℝ) = ⟪x, y⟫_ℝ / σ ^ 2 := by
    rw [div_eq_mul_inv, ← inv_pow]; ring
  rw [hinv]; ring

/-- For every `n : ℕ` and `σ : ℝ`, `gaussianKernel σ` is positive semidefinite on
`EuclideanSpace ℝ (Fin n)`. -/
theorem posSemidef_gaussianKernel (n : ℕ) (σ : ℝ) :
    Matrix.PosSemidef (gaussianKernel (n := n) σ) := by
  let K₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y ↦ Real.exp (2 * ⟪σ⁻¹ • x, σ⁻¹ • y⟫_ℝ)
  have hK₁ : Matrix.PosSemidef K₁ :=
    ((TauCeti.posSemidef_gram ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ σ⁻¹ • x)).smul
      (a := (2 : ℝ)) zero_le_two).real_exp
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.exp (- ‖x‖ ^ 2 / σ ^ 2)
  have hK₂ : Matrix.PosSemidef (fun x y ↦ g x * g y) := by
    simpa only [star_trivial] using TauCeti.posSemidef_rankOne g
  have heq : gaussianKernel (n := n) σ = fun x y ↦ K₁ x y * (g x * g y) := by
    ext x y
    rw [gaussianKernel_apply, neg_norm_sub_sq_div_eq, Real.exp_add, Real.exp_add]
    dsimp [K₁, g]; ring
  exact heq ▸ hK₁.hadamard hK₂

/-- The restriction of `gaussianKernel σ` to any subset `S ⊆ EuclideanSpace ℝ (Fin n)` is
positive semidefinite. -/
theorem posSemidef_gaussianKernel_on {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (σ : ℝ) :
    Matrix.PosSemidef (fun x y : S ↦ gaussianKernel σ x.1 y.1) :=
  (posSemidef_gaussianKernel n σ).submatrix Subtype.val

/-- For every `n : ℕ` and `σ ≠ 0` (in particular `σ > 0`), `gaussianKernel σ` is strictly
positive definite on `EuclideanSpace ℝ (Fin n)`. -/
theorem isStrictlyPosDef_gaussianKernel (n : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    Matrix.IsStrictlyPosDef (gaussianKernel (n := n) σ) := by
  let v : ℝ≥0 := ⟨2 / σ ^ 2, by positivity⟩
  have hv : v ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    exact div_ne_zero two_ne_zero (pow_ne_zero 2 hσ)
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 v
  have hγ_open : γ.IsOpenPosMeasure := ⟨fun U hU hU_ne hγU ↦
    hU.measure_ne_zero MeasureTheory.volume hU_ne
      (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 hv hγU)⟩
  let μ_pi : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ γ)
  have hμ_pi_open : μ_pi.IsOpenPosMeasure := ⟨fun U hU ⟨x, hx⟩ ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
    have hmeas : μ_pi (Metric.ball x r) ≠ 0 := by
      rw [ball_pi x hr, Measure.pi_pi, Finset.prod_ne_zero_iff]
      exact fun i _ ↦ hγ_open.open_pos (Metric.ball (x i) r) Metric.isOpen_ball
        ⟨x i, Metric.mem_ball_self hr⟩
    exact fun hU0 ↦ hmeas (measure_mono_null hball hU0)⟩
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := μ_pi.map (WithLp.toLp 2)
  have hμ_fin : IsFiniteMeasure μ := inferInstance
  have hμ_open : μ.IsOpenPosMeasure := ⟨fun U hU ⟨x, hx⟩ ↦ by
    rw [Measure.map_apply (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable hU.measurableSet]
    exact hμ_pi_open.open_pos (WithLp.toLp 2 ⁻¹' U)
      (hU.preimage (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)))
      ⟨WithLp.ofLp x, by simpa using hx⟩⟩
  have hchar : ∀ w : EuclideanSpace ℝ (Fin n),
      MeasureTheory.charFun μ w = ((Real.exp (- ‖w‖ ^ 2 / σ ^ 2) : ℝ) : ℂ) := by
    intro w
    rw [MeasureTheory.charFun_apply,
      integral_map (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).aemeasurable (by fun_prop)]
    have hprod : (fun y : Fin n → ℝ ↦ Complex.exp (⟪WithLp.toLp 2 y, w⟫_ℝ * Complex.I)) =
        fun y : Fin n → ℝ ↦ ∏ i : Fin n, Complex.exp (((w i * y i : ℝ) : ℂ) * Complex.I) := by
      ext y
      rw [PiLp.inner_apply, ← Complex.exp_sum]
      congr 1; push_cast; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    have hpi_int :
        (∫ y : Fin n → ℝ, ∏ i : Fin n, Complex.exp (((w i * y i : ℝ) : ℂ) * Complex.I)
          ∂Measure.pi (fun _ : Fin n ↦ γ)) =
        ∏ i : Fin n, ∫ t : ℝ, Complex.exp (((w i * t : ℝ) : ℂ) * Complex.I) ∂γ :=
      MeasureTheory.integral_fin_nat_prod_eq_prod
        (fun i t ↦ Complex.exp (((w i * t : ℝ) : ℂ) * Complex.I))
    rw [hprod]
    change (∫ y : Fin n → ℝ, ∏ i : Fin n, Complex.exp (((w i * y i : ℝ) : ℂ) * Complex.I)
      ∂Measure.pi (fun _ : Fin n ↦ γ)) = _
    rw [hpi_int]
    have hfac (i : Fin n) :
        (∫ t : ℝ, Complex.exp (((w i * t : ℝ) : ℂ) * Complex.I) ∂γ) =
          Complex.exp (- (w i : ℂ) ^ 2 / (σ : ℂ) ^ 2) := by
      simp_rw [Complex.ofReal_mul]
      rw [← MeasureTheory.charFun_apply_real, ProbabilityTheory.charFun_gaussianReal]
      have hv_coe : ((v : ℝ) : ℂ) = 2 / (σ : ℂ) ^ 2 := by
        change ((2 / σ ^ 2 : ℝ) : ℂ) = _; push_cast; rfl
      rw [hv_coe]; simp; congr 1; ring
    simp_rw [hfac, ← Complex.exp_sum]
    rw [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    congr 1; push_cast
    simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_div]
  have hsub := (@TauCeti.isStrictlyPositiveDefiniteSub_charFun (EuclideanSpace ℝ (Fin n))
    _ _ _ _ μ hμ_fin hμ_open).re
  rw [TauCeti.isStrictlyPositiveDefiniteSub_iff] at hsub
  have heq : (fun x y : EuclideanSpace ℝ (Fin n) ↦
      ((MeasureTheory.charFun μ (x - y)).re : ℂ)) =
      fun x y : EuclideanSpace ℝ (Fin n) ↦ (gaussianKernel σ x y : ℂ) := by
    ext x y; rw [hchar (x - y), Complex.ofReal_re, gaussianKernel_apply]
  rw [heq] at hsub
  exact (Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ)).mp hsub

/-- For every `n : ℕ` and `σ ≠ 0` (in particular `σ > 0`), the restriction of `gaussianKernel σ`
to any subset `S ⊆ EuclideanSpace ℝ (Fin n)` is strictly positive definite. -/
theorem isStrictlyPosDef_gaussianKernel_on {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    {σ : ℝ} (hσ : σ ≠ 0) :
    Matrix.IsStrictlyPosDef (fun x y : S ↦ gaussianKernel σ x.1 y.1) :=
  (isStrictlyPosDef_gaussianKernel n hσ).comp_injective Subtype.val_injective

end GaussianKernel

/-! ### Laplace kernel -/

section LaplaceKernel

/-- Laplace kernel: `laplaceKernel σ x y = Real.exp (- ‖x - y‖ / σ)` on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def laplaceKernel {n : ℕ} (σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (- ‖x - y‖ / σ)

/-- Definitional unfolding of `laplaceKernel`. -/
theorem laplaceKernel_def {n : ℕ} (σ : ℝ) :
    laplaceKernel (n := n) σ =
      fun x y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (- ‖x - y‖ / σ) := rfl

/-- Pointwise evaluation formula for `laplaceKernel`. -/
@[simp, grind =]
theorem laplaceKernel_apply {n : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    laplaceKernel σ x y = Real.exp (- ‖x - y‖ / σ) := rfl

/-- Gaussian scale-mixture integral identity for exponential decay: for all `a ≥ 0`,
`∫ s in Set.Ioi 0, Real.exp (- s ^ 2 - a ^ 2 / (4 * s ^ 2)) = (√Real.pi / 2) * Real.exp (-a)`. -/
theorem exp_neg_eq_integral_gaussian {a : ℝ} (ha : 0 ≤ a) :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (- s ^ 2 - a ^ 2 / (4 * s ^ 2)) =
      (√Real.pi / 2) * Real.exp (-a) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
      neg_zero, Real.exp_zero, mul_one]
    simpa using integral_gaussian_Ioi (1 : ℝ)
  · let f₁ : ℝ → ℝ := fun s ↦ Real.exp (- s ^ 2 - a ^ 2 / (4 * s ^ 2))
    let f₂ : ℝ → ℝ := fun s ↦ (a / (2 * s ^ 2)) * Real.exp (- s ^ 2 - a ^ 2 / (4 * s ^ 2))
    let φ₁ : ℝ → ℝ := fun s ↦ a / (2 * s)
    let φ₁' : ℝ → ℝ := fun s ↦ - a / (2 * s ^ 2)
    have hφ₁_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ₁ (φ₁' s) (Set.Ioi 0) s :=
      fun s (hs : 0 < s) ↦ by
        have hd : HasDerivAt (fun t : ℝ ↦ (a / 2) * t⁻¹) ((a / 2) * (-(s ^ 2)⁻¹)) s :=
          (hasDerivAt_inv hs.ne').const_mul (a / 2)
        rw [show (fun t : ℝ ↦ (a / 2) * t⁻¹) = φ₁ from funext fun t ↦ by dsimp [φ₁]; ring,
          show (a / 2) * (-(s ^ 2)⁻¹) = φ₁' s from by dsimp [φ₁']; ring] at hd
        exact hd.hasDerivWithinAt
    have hφ₁_inj : InjOn φ₁ (Set.Ioi 0) := fun x (hx : 0 < x) y (hy : 0 < y) hxy ↦ by
      dsimp [φ₁] at hxy; have h2 : 2 * x = 2 * y := by field_simp at hxy; linarith
      linarith
    have hφ₁_im : φ₁ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext u; simp only [mem_image, mem_Ioi, φ₁]
      exact ⟨fun ⟨s, hs, h⟩ ↦ h ▸ by positivity,
        fun hu ↦ ⟨a / (2 * u), by positivity, by field_simp⟩⟩
    have hpt₁ : ∀ s ∈ Set.Ioi (0 : ℝ), |φ₁' s| • f₁ (φ₁ s) = f₂ s :=
      fun s (hs : 0 < s) ↦ by
        have habs : |φ₁' s| = a / (2 * s ^ 2) := by
          dsimp [φ₁']; rw [abs_div, abs_neg, abs_of_pos ha_pos, abs_of_pos (by positivity)]
        have hcomp : f₁ (φ₁ s) = f₁ s := by
          dsimp [f₁, φ₁]; congr 1; field_simp; ring
        rw [smul_eq_mul, habs, hcomp]
    have hcov₁ : (∫ s in Set.Ioi (0 : ℝ), f₁ s) = ∫ s in Set.Ioi (0 : ℝ), f₂ s := by
      have him := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ₁_deriv hφ₁_inj f₁
      rw [hφ₁_im] at him
      exact him.trans (setIntegral_congr_fun measurableSet_Ioi hpt₁)
    have hf₁_int : IntegrableOn f₁ (Set.Ioi (0 : ℝ)) := by
      refine Integrable.mono' (integrable_exp_neg_mul_sq zero_lt_one).integrableOn
        (by fun_prop : Measurable f₁).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by
        have : 0 ≤ a ^ 2 / (4 * s ^ 2) := by positivity
        rw [show (-1 : ℝ) * s ^ 2 = - s ^ 2 by ring]; linarith)
    have hf₂_int : IntegrableOn f₂ (Set.Ioi (0 : ℝ)) :=
      ((integrableOn_image_iff_integrableOn_abs_deriv_smul
        measurableSet_Ioi hφ₁_deriv hφ₁_inj f₁).mp (hφ₁_im.symm ▸ hf₁_int)).congr_fun
        hpt₁ measurableSet_Ioi
    let φ₂ : ℝ → ℝ := fun s ↦ s - a / (2 * s)
    let φ₂' : ℝ → ℝ := fun s ↦ 1 + a / (2 * s ^ 2)
    have hφ₂_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ₂ (φ₂' s) (Set.Ioi 0) s :=
      fun s (hs : 0 < s) ↦ by
        have hd : HasDerivAt (fun t : ℝ ↦ t - (a / 2) * t⁻¹) (1 - (a / 2) * (-(s ^ 2)⁻¹)) s :=
          (hasDerivAt_id s).sub ((hasDerivAt_inv hs.ne').const_mul (a / 2))
        rw [show (fun t : ℝ ↦ t - (a / 2) * t⁻¹) = φ₂ from funext fun t ↦ by dsimp [φ₂]; ring,
          show 1 - (a / 2) * (-(s ^ 2)⁻¹) = φ₂' s from by dsimp [φ₂']; ring] at hd
        exact hd.hasDerivWithinAt
    have hφ₂_inj : InjOn φ₂ (Set.Ioi 0) := fun x (hx : 0 < x) y (hy : 0 < y) hxy ↦ by
      dsimp [φ₂] at hxy
      have hprod : (x - y) * (2 * x * y + a) = 0 := by field_simp at hxy; linarith
      rcases mul_eq_zero.mp hprod with hsub | hpos
      · linarith
      · exact absurd hpos (by positivity)
    have hφ₂_im : φ₂ '' Set.Ioi (0 : ℝ) = Set.univ := by
      ext u; simp only [mem_image, mem_Ioi, mem_univ, iff_true, φ₂]
      let r : ℝ := √(u ^ 2 + 2 * a)
      have hr_gt : |u| < r := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
      have hpos_num : 0 < u + r := by linarith [neg_abs_le u]
      refine ⟨(u + r) / 2, by positivity, ?_⟩
      have hr_sq : r ^ 2 = u ^ 2 + 2 * a := Real.sq_sqrt (by positivity)
      field_simp; linarith
    have hgauss_eq :
        (∫ s in Set.Ioi (0 : ℝ), φ₂' s * Real.exp (- (φ₂ s) ^ 2)) = √Real.pi := by
      have him := integral_image_eq_integral_abs_deriv_smul
        measurableSet_Ioi hφ₂_deriv hφ₂_inj (fun u : ℝ ↦ Real.exp (- u ^ 2))
      rw [hφ₂_im, setIntegral_univ, show (∫ u : ℝ, Real.exp (- u ^ 2)) = √Real.pi by
        simpa using integral_gaussian (1 : ℝ)] at him
      rw [him]
      exact setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
        rw [smul_eq_mul, abs_of_pos (by dsimp [φ₂']; positivity)]
    have hsum_eq :
        2 * (∫ s in Set.Ioi (0 : ℝ), f₁ s) =
          Real.exp (-a) * ∫ s in Set.Ioi (0 : ℝ), φ₂' s * Real.exp (- (φ₂ s) ^ 2) := by
      calc 2 * (∫ s in Set.Ioi (0 : ℝ), f₁ s)
          = (∫ s in Set.Ioi (0 : ℝ), f₁ s) + ∫ s in Set.Ioi (0 : ℝ), f₂ s := by
            rw [← hcov₁, two_mul]
        _ = ∫ s in Set.Ioi (0 : ℝ), (f₁ s + f₂ s) := (integral_add hf₁_int hf₂_int).symm
        _ = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-a) * (φ₂' s * Real.exp (- (φ₂ s) ^ 2)) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
            dsimp [f₁, f₂, φ₂, φ₂']
            rw [show - s ^ 2 - a ^ 2 / (4 * s ^ 2) = -a + - (s - a / (2 * s)) ^ 2 by
              field_simp; ring, Real.exp_add]
            ring
        _ = Real.exp (-a) * ∫ s in Set.Ioi (0 : ℝ), φ₂' s * Real.exp (- (φ₂ s) ^ 2) :=
            integral_const_mul _ _
    rw [hgauss_eq] at hsum_eq
    linarith

/-- Scale-mixture representation of `laplaceKernel σ` in terms of `gaussianKernel (2 * s * σ)`
for `σ > 0`. -/
theorem laplaceKernel_eq_integral_gaussian {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    (√Real.pi / 2) * laplaceKernel σ x y =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (- s ^ 2) * gaussianKernel (2 * s * σ) x y := by
  have hid := exp_neg_eq_integral_gaussian (a := ‖x - y‖ / σ) (by positivity)
  rw [laplaceKernel_apply, neg_div, ← hid]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  rw [gaussianKernel_apply, ← Real.exp_add]
  congr 1; field_simp; ring

private lemma integrableOn_gaussianKernel_scale {n : ℕ} (σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (- s ^ 2) * gaussianKernel (2 * s * σ) x y)
      (Set.Ioi (0 : ℝ)) := by
  refine Integrable.mono' (integrable_exp_neg_mul_sq zero_lt_one).integrableOn ?_ ?_
  · simp_rw [gaussianKernel_apply]
    exact (by fun_prop : Measurable fun s : ℝ ↦
      Real.exp (- s ^ 2) * Real.exp (- ‖x - y‖ ^ 2 / (2 * s * σ) ^ 2)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    have hnonneg : 0 ≤ Real.exp (- s ^ 2) * gaussianKernel (2 * s * σ) x y := by
      rw [gaussianKernel_apply]; positivity
    rw [Real.norm_of_nonneg hnonneg, gaussianKernel_apply]
    have hle : Real.exp (- ‖x - y‖ ^ 2 / (2 * s * σ) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _))
    simpa using mul_le_of_le_one_right (Real.exp_pos _).le hle

private lemma laplaceKernel_quadForm_eq_integral {n m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (c : Fin m → ℝ) :
    (√Real.pi / 2) * (∑ i, ∑ j, c i * laplaceKernel σ (x i) (x j) * c j) =
      ∫ s in Set.Ioi (0 : ℝ),
        Real.exp (- s ^ 2) *
          (∑ i, ∑ j, c i * gaussianKernel (2 * s * σ) (x i) (x j) * c j) := by
  have hint (i j : Fin m) :
      IntegrableOn (fun s : ℝ ↦ c i * c j *
        (Real.exp (- s ^ 2) * gaussianKernel (2 * s * σ) (x i) (x j))) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_gaussianKernel_scale σ (x i) (x j)).const_mul (c i * c j)
  have hterm (i j : Fin m) :
      (√Real.pi / 2) * (c i * laplaceKernel σ (x i) (x j) * c j) =
        ∫ s in Set.Ioi (0 : ℝ), c i * c j *
          (Real.exp (- s ^ 2) * gaussianKernel (2 * s * σ) (x i) (x j)) := by
    calc (√Real.pi / 2) * (c i * laplaceKernel σ (x i) (x j) * c j)
        = (c i * c j) * ((√Real.pi / 2) * laplaceKernel σ (x i) (x j)) := by ring
      _ = (c i * c j) * ∫ s in Set.Ioi (0 : ℝ),
            Real.exp (- s ^ 2) * gaussianKernel (2 * s * σ) (x i) (x j) := by
          rw [laplaceKernel_eq_integral_gaussian hσ]
      _ = ∫ s in Set.Ioi (0 : ℝ), c i * c j *
            (Real.exp (- s ^ 2) * gaussianKernel (2 * s * σ) (x i) (x j)) :=
          (integral_const_mul _ _).symm
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, hterm, ← integral_finsetSum Finset.univ fun j _ ↦ hint _ j]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- For every `n : ℕ` and `σ > 0`, `laplaceKernel σ` is positive semidefinite on
`EuclideanSpace ℝ (Fin n)`. -/
theorem posSemidef_laplaceKernel (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Matrix.PosSemidef (laplaceKernel (n := n) σ) := by
  refine TauCeti.posSemidef_iff_finite_sum.{0, 0, 0}.mpr ⟨fun a b ↦ ?_, fun {ι} _ x c ↦ ?_⟩
  · simp [laplaceKernel_apply, norm_sub_rev]
  · simp only [star_trivial]
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    have hq : (∑ i : ι, ∑ j : ι, c i * laplaceKernel σ (x i) (x j) * c j) =
        ∑ i : Fin (Fintype.card ι), ∑ j : Fin (Fintype.card ι),
          (c ∘ e) i * laplaceKernel σ ((x ∘ e) i) ((x ∘ e) j) * (c ∘ e) j := by
      rw [← e.sum_comp]
      exact Finset.sum_congr rfl fun i _ ↦ (e.sum_comp _).symm
    rw [hq]
    have hpi : 0 < √Real.pi / 2 := div_pos (Real.sqrt_pos.mpr Real.pi_pos) zero_lt_two
    have hint : 0 ≤ (√Real.pi / 2) *
        (∑ i : Fin (Fintype.card ι), ∑ j : Fin (Fintype.card ι),
          (c ∘ e) i * laplaceKernel σ ((x ∘ e) i) ((x ∘ e) j) * (c ∘ e) j) := by
      rw [laplaceKernel_quadForm_eq_integral hσ (x ∘ e) (c ∘ e)]
      refine integral_nonneg fun s ↦ mul_nonneg (Real.exp_pos _).le ?_
      simpa using (TauCeti.posSemidef_iff_finite_sum.mp
        (posSemidef_gaussianKernel n (2 * s * σ))).2 (x ∘ e) (c ∘ e)
    exact nonneg_of_mul_nonneg_right hint hpi

/-- For every `n : ℕ` and `σ > 0`, the restriction of `laplaceKernel σ` to any subset
`S ⊆ EuclideanSpace ℝ (Fin n)` is positive semidefinite. -/
theorem posSemidef_laplaceKernel_on {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    {σ : ℝ} (hσ : 0 < σ) :
    Matrix.PosSemidef (fun x y : S ↦ laplaceKernel σ x.1 y.1) :=
  (posSemidef_laplaceKernel n hσ).submatrix Subtype.val

/-- For every `n : ℕ` and `σ > 0`, `laplaceKernel σ` is strictly positive definite on
`EuclideanSpace ℝ (Fin n)`. -/
theorem isStrictlyPosDef_laplaceKernel (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Matrix.IsStrictlyPosDef (laplaceKernel (n := n) σ) := by
  refine Matrix.isStrictlyPosDef_iff_sum_pos.mpr ⟨fun x y ↦ ?_, fun m x hx c hc ↦ ?_⟩
  · simp [laplaceKernel_apply, norm_sub_rev]
  · have hpi : 0 < √Real.pi / 2 := div_pos (Real.sqrt_pos.mpr Real.pi_pos) zero_lt_two
    let g : ℝ → ℝ := fun s ↦
      Real.exp (- s ^ 2) * (∑ i : Fin m, ∑ j : Fin m,
        c i * gaussianKernel (2 * s * σ) (x i) (x j) * c j)
    have hg_nonneg : ∀ s : ℝ, 0 ≤ g s := fun s ↦
      mul_nonneg (Real.exp_pos _).le <| by
        simpa using (TauCeti.posSemidef_iff_finite_sum.mp
          (posSemidef_gaussianKernel n (2 * s * σ))).2 x c
    have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
      have hterm (i j : Fin m) :
          IntegrableOn (fun s : ℝ ↦ c i * c j *
            (Real.exp (- s ^ 2) * gaussianKernel (2 * s * σ) (x i) (x j)))
            (Set.Ioi (0 : ℝ)) :=
        (integrableOn_gaussianKernel_scale σ (x i) (x j)).const_mul (c i * c j)
      have heq : g = fun s : ℝ ↦ ∑ i : Fin m, ∑ j : Fin m,
          c i * c j * (Real.exp (- s ^ 2) * gaussianKernel (2 * s * σ) (x i) (x j)) := by
        ext s; dsimp [g]; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq]
      exact integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hterm i j
    have hg1_pos : 0 < g 1 := by
      have hgauss := (Matrix.isStrictlyPosDef_iff_sum_pos.mp
        (isStrictlyPosDef_gaussianKernel n (by positivity : 2 * σ ≠ 0))).2 m x hx c hc
      change 0 < ∑ i : Fin m, ∑ j : Fin m,
        c i * gaussianKernel (2 * σ) (x i) (x j) * c j at hgauss
      dsimp [g]; rw [mul_one]; exact mul_pos (Real.exp_pos _) hgauss
    have hg_cont : ContinuousAt g 1 := by dsimp [g]; fun_prop (disch := positivity)
    have hnhds : Function.support g ∩ Set.Ioi (0 : ℝ) ∈ 𝓝 (1 : ℝ) :=
      Filter.inter_mem (hg_cont.eventually_ne hg1_pos.ne') (isOpen_Ioi.mem_nhds zero_lt_one)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hg_meas : Measurable g := by dsimp [g]; fun_prop
    have hsupp_pos : 0 < MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)) (Function.support g) := by
      rw [Measure.restrict_apply (measurableSet_support hg_meas)]
      exact lt_of_lt_of_le (Metric.measure_ball_pos MeasureTheory.volume 1 hr) (measure_mono hball)
    have hint_pos : 0 < ∫ s in Set.Ioi (0 : ℝ), g s :=
      (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hg_nonneg) hg_int).mpr hsupp_pos
    rw [← laplaceKernel_quadForm_eq_integral hσ x c] at hint_pos
    exact pos_of_mul_pos_right hint_pos hpi.le

/-- For every `n : ℕ` and `σ > 0`, the restriction of `laplaceKernel σ` to any subset
`S ⊆ EuclideanSpace ℝ (Fin n)` is strictly positive definite. -/
theorem isStrictlyPosDef_laplaceKernel_on {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    {σ : ℝ} (hσ : 0 < σ) :
    Matrix.IsStrictlyPosDef (fun x y : S ↦ laplaceKernel σ x.1 y.1) :=
  (isStrictlyPosDef_laplaceKernel n hσ).comp_injective Subtype.val_injective

end LaplaceKernel

end Papers.arxiv_2311_12624
