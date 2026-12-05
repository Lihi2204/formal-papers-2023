module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaimae Mezzat, Samir Kabbaj, Abdelkarim
   Bourouihia, "$K$-$b$-frames for Hilbert spaces and the $b$-adjoint operator",
   arXiv:2303.16057, https://arxiv.org/abs/2303.16057. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Papers.arxiv_2303_16057.FramePredicates

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.NumberTheory.ZetaValues

/-!
# Concrete Finite-Dimensional and $L^2$ $b$-Frame and $K$-$b$-Frame Examples

This module formalizes concrete finite-dimensional and $L^2$ examples of $b$-complete families,
$b$-frames, tight $b$-frames, and $K$-$b$-frames on canonical Hilbert and Banach carriers
(`EuclideanSpace`, `MeasureTheory.Lp`, and `WithLp 2`), under standard Lean axioms:

* Finite-dimensional $\mathbb{R}^4 \times \mathbb{R}^2 \to \mathbb{R}^3$ tight $b$-frame
  (`ex2Bilinear`, `ex2Family`, `isBComplete_ex2Family`, `isTightBFrameWithBound_ex2Family`,
  `not_isBOrthonormal_ex2Family`, `not_isBBasis_ex2Family`, `not_isBOrthonormalBasis_ex2Family`).
* Finite-dimensional $\mathbb{R}^3 \times \mathbb{R}^2 \to \mathbb{R}^4$ $b$-frame (`ex3Bilinear`,
  `ex3Family`, `isBFrameWithBounds_ex3Family_sharp`, `isBFrameWithBounds_ex3Family`).
* Tight $(\pi^2 / 6)$-$b$-frame on $L^2(\mu)$ and $L^2(\mathbb{C})$ (`ex4MulBilinear`,
  `ex4HarmonicFamily`, `isTightBFrameWithBound_ex4HarmonicFamily_measure`,
  `isTightBFrameWithBound_ex4HarmonicFamily`).
* Direct-sum operator $K$-$b$-frame on $\mathcal{Z}_1 \oplus_2 \mathcal{Z}_2$
  (`ex5EvalBilinear`, `ex5DirectSumBilinear`, `ex5ProjFirst`,
  `isKBFrameWithBounds_ex5DirectSum`, `not_isBFrame_ex5DirectSum`).
* Finite-dimensional $K$-$b$-frame on $\mathbb{R}^4$ and $\mathbb{C}^4$ (`ex6Bilinear`,
  `surjective_ex6Bilinear`, `ex6Family`, `ex6Proj`, `isBBesselWithBound_ex6Family`,
  `isKBFrameWithBounds_ex6Family`, `not_isBFrame_ex6Family`).
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap MeasureTheory
open scoped ENNReal InnerProduct InnerProductSpace NNReal ComplexConjugate

namespace Papers.arxiv_2303_16057

/-! ### Internal unweighted $L^2 \times L^\infty \to L^2$ multiplication helpers -/

section PrivateLpMul

private def lpMulCLM {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ ⊤ μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ 2 ⊤ 2

private lemma coeFn_lpMulCLM {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (h : Lp ℂ 2 μ) (g : Lp ℂ ⊤ μ) :
    lpMulCLM μ h g =ᵐ[μ] fun x ↦ h x * g x :=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder h g

private lemma opNorm_mul_complex_le_one : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun _ ↦ by simp [one_mul]

private lemma norm_lpMulCLM_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (h : Lp ℂ 2 μ) (g : Lp ℂ ⊤ μ) :
    ‖lpMulCLM μ h g‖ ≤ ‖h‖ * ‖g‖ := by
  calc ‖lpMulCLM μ h g‖
      ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖h‖ * ‖g‖ :=
        (ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le h g
    _ ≤ 1 * ‖h‖ * ‖g‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right opNorm_mul_complex_le_one (norm_nonneg h)) (norm_nonneg g)
    _ = ‖h‖ * ‖g‖ := by ring

private lemma memLp_star_top {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : Lp ℂ ⊤ μ) :
    MemLp (fun x ↦ star (g x)) ⊤ μ :=
  (Lp.memLp g).of_le
    (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g))
    (Eventually.of_forall fun _ ↦ by simp)

private def conjTopLp {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : Lp ℂ ⊤ μ) :
    Lp ℂ ⊤ μ :=
  (memLp_star_top g).toLp (fun x ↦ star (g x))

private lemma coeFn_conjTopLp {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : Lp ℂ ⊤ μ) :
    conjTopLp g =ᵐ[μ] fun x ↦ star (g x) :=
  (memLp_star_top g).coeFn_toLp

private lemma bDual_lpMulCLM_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Lp ℂ 2 μ) (g : Lp ℂ ⊤ μ) :
    bDual (lpMulCLM μ) f g = lpMulCLM μ f (conjTopLp g) := by
  refine ((eq_bDual_iff_forall_inner_eq (𝕜 := ℂ)).mpr fun h ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpMulCLM μ f (conjTopLp g), coeFn_conjTopLp g,
    coeFn_lpMulCLM μ h g] with x hfg hconj hhg
  rw [hfg, hconj, hhg]
  simp only [RCLike.inner_apply, map_mul, starRingEnd_apply]
  ring

private lemma coeFn_bDual_lpMulCLM {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Lp ℂ 2 μ) (g : Lp ℂ ⊤ μ) :
    bDual (lpMulCLM μ) f g =ᵐ[μ] fun x ↦ star (g x) * f x := by
  rw [bDual_lpMulCLM_eq]
  filter_upwards [coeFn_lpMulCLM μ f (conjTopLp g), coeFn_conjTopLp g] with x hfg hconj
  rw [hfg, hconj, mul_comm]

end PrivateLpMul

/-! ### Finite-dimensional $\mathbb{R}^4 \times \mathbb{R}^2 \to \mathbb{R}^3$ tight $b$-frame -/

section Example2

private def ex2BilinearLinear :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mk₂ ℝ (fun h x ↦ !₂[h 0 * x 0, h 0 * x 1, h 1 * x 0])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

private lemma norm_ex2BilinearLinear_le (h : EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖ex2BilinearLinear h x‖ ≤ 1 * ‖h‖ * ‖x‖ := by
  have hsq : ‖ex2BilinearLinear h x‖ ^ 2 ≤ (1 * ‖h‖ * ‖x‖) ^ 2 := by
    rw [mul_pow, mul_pow, one_pow, one_mul, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_two]
    simp only [ex2BilinearLinear, LinearMap.mk₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    nlinarith [sq_nonneg (h 1 * x 1), sq_nonneg (h 2), sq_nonneg (h 3),
      sq_nonneg (x 0), sq_nonneg (x 1)]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Bounded bilinear map `b : ℝ^4 × ℝ^2 → ℝ^3` given by `b(h, x) = (h₀ x₀, h₀ x₁, h₁ x₀)`. -/
def ex2Bilinear :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mkBilinearCLM ex2BilinearLinear 1 norm_ex2BilinearLinear_le

@[simp, grind =] theorem ex2Bilinear_apply (h : EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ex2Bilinear h x = !₂[h 0 * x 0, h 0 * x 1, h 1 * x 0] := by
  rw [ex2Bilinear, mkBilinearCLM_apply]; rfl

/-- Exact squared-norm identity
`‖ex2Bilinear h x‖ ^ 2 = (h₀^2 + h₁^2)(x₀^2 + x₁^2) - (h₁ x₁)^2`. -/
theorem norm_ex2Bilinear_sq (h : EuclideanSpace ℝ (Fin 4)) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖ex2Bilinear h x‖ ^ 2 =
      ((h 0) ^ 2 + (h 1) ^ 2) * ((x 0) ^ 2 + (x 1) ^ 2) - (h 1 * x 1) ^ 2 := by
  rw [ex2Bilinear_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Norm inequality `‖ex2Bilinear h x‖ ≤ ‖h‖ * ‖x‖` (with constant `β = 1`). -/
theorem norm_ex2Bilinear_le (h : EuclideanSpace ℝ (Fin 4)) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖ex2Bilinear h x‖ ≤ ‖h‖ * ‖x‖ := by
  simpa [ex2Bilinear, one_mul] using norm_ex2BilinearLinear_le h x

/-- Explicit formula for the $b$-dual product of `ex2Bilinear`:
`bDual ex2Bilinear z x = (x₀ z₀ + x₁ z₁, x₀ z₂, 0, 0)`. -/
@[simp, grind =] theorem bDual_ex2Bilinear (z : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) :
    bDual ex2Bilinear z x = !₂[x 0 * z 0 + x 1 * z 1, x 0 * z 2, 0, 0] := by
  refine (eq_bDual_iff_forall_inner_eq.mpr fun h ↦ ?_).symm
  rw [ex2Bilinear_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply,
    conj_trivial]
  ring

/-- The two-vector family `X₀ = f₀ - f₁ = (1, -1)`, `X₁ = f₀ + f₁ = (1, 1)` in `ℝ^2`. -/
def ex2Family : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, -1]
  | 1 => !₂[1, 1]

@[simp, grind =] theorem ex2Family_zero : ex2Family 0 = !₂[(1 : ℝ), -1] := by rfl

@[simp, grind =] theorem ex2Family_one : ex2Family 1 = !₂[(1 : ℝ), 1] := by rfl

/-- The family `ex2Family` is $b$-complete for `ex2Bilinear` in `ℝ^3`. -/
theorem isBComplete_ex2Family : IsBComplete ex2Bilinear ex2Family := by
  rw [isBComplete_iff]
  intro z hz
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) (hz 0)
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) (hz 1)
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) (hz 0)
  simp only [bDual_ex2Bilinear, ex2Family_zero, ex2Family_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, PiLp.zero_apply] at h0 h1 h2
  ext i
  fin_cases i <;> simp <;> linarith

/-- Exact frame-energy identity `∑ i, ‖bDual ex2Bilinear z (ex2Family i)‖ ^ 2 = 2 * ‖z‖ ^ 2`. -/
theorem sum_norm_bDual_ex2Family_sq (z : EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin 2, ‖bDual ex2Bilinear z (ex2Family i)‖ ^ 2) = 2 * ‖z‖ ^ 2 := by
  rw [Fin.sum_univ_two, ex2Family_zero, ex2Family_one, bDual_ex2Bilinear, bDual_ex2Bilinear,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The family `ex2Family` forms a `2`-tight $b$-frame for `ℝ^3`. -/
theorem isTightBFrameWithBound_ex2Family :
    IsTightBFrameWithBound ex2Bilinear ex2Family 2 := by
  rw [isTightBFrameWithBound_iff, isBFrameWithBounds_iff]
  refine ⟨by norm_num, le_rfl, fun z ↦ ⟨hasSum_fintype _ |>.summable, ?_, ?_⟩⟩ <;>
    rw [tsum_fintype, sum_norm_bDual_ex2Family_sq]

/-- The family `ex2Family` is not $b$-orthonormal because `ex2Bilinear` annihilates `e₂ ∈ ℝ^4`. -/
theorem not_isBOrthonormal_ex2Family : ¬ IsBOrthonormal ex2Bilinear ex2Family := by
  intro horth
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 2)
    (horth.bDual_self (!₂[(0 : ℝ), 0, 1, 0]) 0)
  simp only [ex2Bilinear_apply, ex2Family_zero, bDual_ex2Bilinear, Matrix.cons_val] at h2
  norm_num at h2

/-- The family `ex2Family` is not a $b$-basis because coefficients in `span {e₂, e₃} ≤ ℝ^4` lie in
the left kernel of `ex2Bilinear`, violating uniqueness of expansions. -/
theorem not_isBBasis_ex2Family : ¬ IsBBasis ex2Bilinear ex2Family := by
  rw [isBBasis_iff]
  intro hbasis
  obtain ⟨_, _, huniq⟩ := hbasis 0
  let c₀ : Fin 2 → EuclideanSpace ℝ (Fin 4) := fun _ ↦ 0
  let c₁ : Fin 2 → EuclideanSpace ℝ (Fin 4) := fun _ ↦ !₂[0, 0, 1, 0]
  have hc₀ : HasSum (fun i ↦ ex2Bilinear (c₀ i) (ex2Family i)) 0 := by simp [c₀]
  have hzero_c₁ : (fun i ↦ ex2Bilinear (c₁ i) (ex2Family i)) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [c₁]
  have hc₁ : HasSum (fun i ↦ ex2Bilinear (c₁ i) (ex2Family i)) 0 := by
    rw [hzero_c₁]; exact hasSum_zero
  have hcoord := congrArg (fun f : Fin 2 → EuclideanSpace ℝ (Fin 4) ↦ f 0 2)
    ((huniq c₁ hc₁).trans (huniq c₀ hc₀).symm)
  simp [c₀, c₁] at hcoord

/-- The family `ex2Family` is not a $b$-orthonormal basis in `ℝ^3`. -/
theorem not_isBOrthonormalBasis_ex2Family : ¬ IsBOrthonormalBasis ex2Bilinear ex2Family := by
  rw [isBOrthonormalBasis_iff]
  exact fun h ↦ not_isBOrthonormal_ex2Family h.2

end Example2

/-! ### Finite-dimensional $\mathbb{R}^3 \times \mathbb{R}^2 \to \mathbb{R}^4$ $b$-frame -/

section Example3

private def ex3BilinearLinear :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.mk₂ ℝ
    (fun h x ↦ !₂[(h 0 + h 2) * x 0, (h 0 + h 2) * x 1, h 1 * x 0, h 1 * x 1])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

private lemma norm_ex3BilinearLinear_sq_le (h : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖ex3BilinearLinear h x‖ ^ 2 ≤ 2 * ‖h‖ ^ 2 * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [ex3BilinearLinear, LinearMap.mk₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  nlinarith [sq_nonneg (h 0 - h 2), sq_nonneg (h 1), sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma norm_ex3BilinearLinear_le (h : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖ex3BilinearLinear h x‖ ≤ Real.sqrt 2 * ‖h‖ * ‖x‖ := by
  have hsq : ‖ex3BilinearLinear h x‖ ^ 2 ≤ (Real.sqrt 2 * ‖h‖ * ‖x‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    exact norm_ex3BilinearLinear_sq_le h x
  exact le_of_sq_le_sq hsq (by positivity)

/-- Bounded bilinear map `b : ℝ^3 × ℝ^2 → ℝ^4` given by
`b(h, x) = ((h₀ + h₂) x₀, (h₀ + h₂) x₁, h₁ x₀, h₁ x₁)`. -/
def ex3Bilinear :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  mkBilinearCLM ex3BilinearLinear (Real.sqrt 2) norm_ex3BilinearLinear_le

@[simp, grind =] theorem ex3Bilinear_apply (h : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ex3Bilinear h x = !₂[(h 0 + h 2) * x 0, (h 0 + h 2) * x 1, h 1 * x 0, h 1 * x 1] := by
  rw [ex3Bilinear, mkBilinearCLM_apply]; rfl

/-- Squared-norm upper bound `‖ex3Bilinear h x‖ ^ 2 ≤ 2 * ‖h‖ ^ 2 * ‖x‖ ^ 2`. -/
theorem norm_ex3Bilinear_sq_le (h : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖ex3Bilinear h x‖ ^ 2 ≤ 2 * ‖h‖ ^ 2 * ‖x‖ ^ 2 := by
  simpa [ex3Bilinear] using norm_ex3BilinearLinear_sq_le h x

/-- Norm bound `‖ex3Bilinear h x‖ ≤ √2 * ‖h‖ * ‖x‖`. -/
theorem norm_ex3Bilinear_le (h : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖ex3Bilinear h x‖ ≤ Real.sqrt 2 * ‖h‖ * ‖x‖ := by
  simpa [ex3Bilinear] using norm_ex3BilinearLinear_le h x

/-- Explicit formula for the $b$-dual product of `ex3Bilinear`:
`bDual ex3Bilinear z x = (x₀ z₀ + x₁ z₁, x₀ z₂ + x₁ z₃, x₀ z₀ + x₁ z₁)`. -/
@[simp, grind =] theorem bDual_ex3Bilinear (z : EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 2)) :
    bDual ex3Bilinear z x =
      !₂[x 0 * z 0 + x 1 * z 1, x 0 * z 2 + x 1 * z 3, x 0 * z 0 + x 1 * z 1] := by
  refine (eq_bDual_iff_forall_inner_eq.mpr fun h ↦ ?_).symm
  rw [ex3Bilinear_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply,
    conj_trivial]
  ring

/-- The two-vector family `y₀ = f₀ + f₁ = (1, 1)`, `y₁ = f₀ - f₁ = (1, -1)` in `ℝ^2`. -/
def ex3Family : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 1]
  | 1 => !₂[1, -1]

@[simp, grind =] theorem ex3Family_zero : ex3Family 0 = !₂[(1 : ℝ), 1] := by rfl

@[simp, grind =] theorem ex3Family_one : ex3Family 1 = !₂[(1 : ℝ), -1] := by rfl

/-- Exact frame-energy identity
`∑ i, ‖bDual ex3Bilinear z (ex3Family i)‖ ^ 2 = 4 z₀^2 + 4 z₁^2 + 2 z₂^2 + 2 z₃^2`. -/
theorem sum_norm_bDual_ex3Family_sq (z : EuclideanSpace ℝ (Fin 4)) :
    (∑ i : Fin 2, ‖bDual ex3Bilinear z (ex3Family i)‖ ^ 2) =
      4 * (z 0) ^ 2 + 4 * (z 1) ^ 2 + 2 * (z 2) ^ 2 + 2 * (z 3) ^ 2 := by
  rw [Fin.sum_univ_two, ex3Family_zero, ex3Family_one, bDual_ex3Bilinear, bDual_ex3Bilinear,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Sharp `(2, 4)`-$b$-frame bounds for `ex3Family` in `ℝ^4`. -/
theorem isBFrameWithBounds_ex3Family_sharp :
    IsBFrameWithBounds ex3Bilinear ex3Family 2 4 := by
  rw [isBFrameWithBounds_iff]
  refine ⟨by norm_num, by norm_num, fun z ↦ ⟨hasSum_fintype _ |>.summable, ?_, ?_⟩⟩ <;>
    { rw [tsum_fintype, sum_norm_bDual_ex3Family_sq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_four]
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)] }

/-- The `(1, 4)`-$b$-frame bounds for `ex3Family` in `ℝ^4`. -/
theorem isBFrameWithBounds_ex3Family :
    IsBFrameWithBounds ex3Bilinear ex3Family 1 4 := by
  rw [isBFrameWithBounds_iff]
  refine ⟨by norm_num, by norm_num, fun z ↦ ⟨hasSum_fintype _ |>.summable, ?_, ?_⟩⟩ <;>
    { rw [tsum_fintype, sum_norm_bDual_ex3Family_sq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_four]
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)] }

end Example3

/-! ### Tight $(\pi^2 / 6)$-$b$-frame on $L^2(\mu)$ and $L^2(\mathbb{C})$ -/

section Example4

/-- Pointwise multiplication `b : L^2(μ) × L^∞(μ) → L^2(μ)` sending `(h, g)` to `h * g`. -/
def ex4MulBilinear {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ ⊤ μ →L[ℂ] Lp ℂ 2 μ :=
  lpMulCLM μ

/-- Pointwise almost-everywhere formula for `ex4MulBilinear`. -/
theorem coeFn_ex4MulBilinear {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (h : Lp ℂ 2 μ) (g : Lp ℂ ⊤ μ) :
    ex4MulBilinear μ h g =ᵐ[μ] fun t ↦ h t * g t :=
  coeFn_lpMulCLM μ h g

/-- Norm bound `‖ex4MulBilinear μ h g‖ ≤ ‖h‖ * ‖g‖`. -/
theorem norm_ex4MulBilinear_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (h : Lp ℂ 2 μ) (g : Lp ℂ ⊤ μ) :
    ‖ex4MulBilinear μ h g‖ ≤ ‖h‖ * ‖g‖ :=
  norm_lpMulCLM_le μ h g

/-- Pointwise almost-everywhere formula `bDual (ex4MulBilinear μ) f g =ᵐ[μ] conj(g) * f`. -/
theorem coeFn_bDual_ex4MulBilinear {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Lp ℂ 2 μ) (g : Lp ℂ ⊤ μ) :
    bDual (ex4MulBilinear μ) f g =ᵐ[μ] fun t ↦ star (g t) * f t :=
  coeFn_bDual_lpMulCLM μ f g

private def oneTopLp {α : Type*} [MeasurableSpace α] (μ : Measure α) : Lp ℂ ⊤ μ :=
  (memLp_top_const (1 : ℂ)).toLp (fun _ ↦ (1 : ℂ))

private lemma coeFn_oneTopLp {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    oneTopLp μ =ᵐ[μ] fun _ ↦ (1 : ℂ) :=
  (memLp_top_const (1 : ℂ)).coeFn_toLp

private lemma bDual_ex4MulBilinear_oneTopLp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Lp ℂ 2 μ) :
    bDual (ex4MulBilinear μ) f (oneTopLp μ) = f := by
  ext1
  filter_upwards [coeFn_bDual_ex4MulBilinear μ f (oneTopLp μ), coeFn_oneTopLp μ] with t hbd hone
  rw [hbd, hone, star_one, one_mul]

/-- The constant harmonic sequence `g_i(t) = 1 / (i + 1)` in `L^∞(μ)`. -/
def ex4HarmonicFamily {α : Type*} [MeasurableSpace α] (μ : Measure α) (i : ℕ) : Lp ℂ ⊤ μ :=
  ((1 / (i + 1 : ℝ) : ℝ) : ℂ) • oneTopLp μ

/-- Pointwise almost-everywhere formula `ex4HarmonicFamily μ i (t) = 1 / (i + 1)`. -/
theorem coeFn_ex4HarmonicFamily {α : Type*} [MeasurableSpace α] (μ : Measure α) (i : ℕ) :
    ex4HarmonicFamily μ i =ᵐ[μ] fun _ ↦ ((1 / (i + 1 : ℝ) : ℝ) : ℂ) := by
  unfold ex4HarmonicFamily
  filter_upwards [Lp.coeFn_smul ((1 / (i + 1 : ℝ) : ℝ) : ℂ) (oneTopLp μ),
    coeFn_oneTopLp μ] with t hsmul hone
  rw [hsmul, Pi.smul_apply, hone, smul_eq_mul, mul_one]

/-- Exact $b$-dual evaluation
`bDual (ex4MulBilinear μ) f (ex4HarmonicFamily μ i) = (i + 1)⁻¹ • f`. -/
@[simp, grind =] theorem bDual_ex4HarmonicFamily {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : Lp ℂ 2 μ) (i : ℕ) :
    bDual (ex4MulBilinear μ) f (ex4HarmonicFamily μ i) =
      ((1 / (i + 1 : ℝ) : ℝ) : ℂ) • f := by
  unfold ex4HarmonicFamily
  rw [bDual_smul_right, bDual_ex4MulBilinear_oneTopLp, Complex.star_def, Complex.conj_ofReal]

/-- Squared-norm identity
`‖bDual (ex4MulBilinear μ) f (ex4HarmonicFamily μ i)‖ ^ 2 = (1 / (i + 1)^2) * ‖f‖ ^ 2`. -/
theorem norm_bDual_ex4HarmonicFamily_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Lp ℂ 2 μ) (i : ℕ) :
    ‖bDual (ex4MulBilinear μ) f (ex4HarmonicFamily μ i)‖ ^ 2 =
      (1 / (i + 1 : ℝ) ^ 2) * ‖f‖ ^ 2 := by
  have hpos : (0 : ℝ) ≤ 1 / (i + 1 : ℝ) := by positivity
  rw [bDual_ex4HarmonicFamily, norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos, mul_pow,
    one_div_pow, one_div]

private lemma hasSum_inv_succ_sq :
    HasSum (fun i : ℕ ↦ 1 / (i + 1 : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two

/-- For any measure `μ`, `ex4HarmonicFamily μ` is a tight `(π^2 / 6)`-$b$-frame for `L^2(μ)`. -/
theorem isTightBFrameWithBound_ex4HarmonicFamily_measure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) :
    IsTightBFrameWithBound (ex4MulBilinear μ) (ex4HarmonicFamily μ) (Real.pi ^ 2 / 6) := by
  rw [isTightBFrameWithBound_iff, isBFrameWithBounds_iff]
  refine ⟨by positivity, le_rfl, fun f ↦ ?_⟩
  have hsum : HasSum (fun i : ℕ ↦ ‖bDual (ex4MulBilinear μ) f (ex4HarmonicFamily μ i)‖ ^ 2)
      ((Real.pi ^ 2 / 6) * ‖f‖ ^ 2) := by
    simp_rw [norm_bDual_ex4HarmonicFamily_sq]
    exact hasSum_inv_succ_sq.mul_right (‖f‖ ^ 2)
  exact ⟨hsum.summable, hsum.tsum_eq.ge, hsum.tsum_eq.le⟩

/-- On `L^2(ℂ)` with planar Lebesgue measure, `g_i(t) = 1 / (i + 1)` forms a tight
`(π^2 / 6)`-$b$-frame. -/
theorem isTightBFrameWithBound_ex4HarmonicFamily :
    IsTightBFrameWithBound (ex4MulBilinear (MeasureTheory.volume : Measure ℂ))
      (ex4HarmonicFamily (MeasureTheory.volume : Measure ℂ)) (Real.pi ^ 2 / 6) :=
  isTightBFrameWithBound_ex4HarmonicFamily_measure MeasureTheory.volume

end Example4

/-! ### Operator direct-sum $K$-$b$-frame on $\mathcal{Z}_1 \oplus_2 \mathcal{Z}_2$ -/

section Example5

variable {𝕜 H₁ H₂ Z₁ Z₂ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
  [NormedAddCommGroup Z₁] [InnerProductSpace 𝕜 Z₁]
  [NormedAddCommGroup Z₂] [InnerProductSpace 𝕜 Z₂]

/-- Canonical operator-evaluation bilinear map `H₁ × (H₁ →L[𝕜] Z₁) → Z₁` sending `(h₁, t₁)` to
`t₁ h₁`. -/
def ex5EvalBilinear : H₁ →L[𝕜] (H₁ →L[𝕜] Z₁) →L[𝕜] Z₁ :=
  (ContinuousLinearMap.id 𝕜 (H₁ →L[𝕜] Z₁)).flip

@[simp, grind =] theorem ex5EvalBilinear_apply (h₁ : H₁) (t₁ : H₁ →L[𝕜] Z₁) :
    ex5EvalBilinear h₁ t₁ = t₁ h₁ := by rfl

/-- The $b$-dual product for operator evaluation is the Hilbert-space adjoint evaluation
`t₁.adjoint z₁`. -/
@[simp, grind =] theorem bDual_ex5EvalBilinear [CompleteSpace H₁] [CompleteSpace Z₁]
    (z₁ : Z₁) (t₁ : H₁ →L[𝕜] Z₁) :
    bDual (ex5EvalBilinear (𝕜 := 𝕜) (H₁ := H₁) (Z₁ := Z₁)) z₁ t₁ = t₁.adjoint z₁ := by
  refine (eq_bDual_iff_forall_inner_eq.mpr fun h₁ ↦ ?_).symm
  rw [ex5EvalBilinear_apply, ContinuousLinearMap.adjoint_inner_right]

private def ex5DirectSumLinear :
    WithLp 2 (H₁ × H₂) →ₗ[𝕜] ((H₁ →L[𝕜] Z₁) × (H₂ →L[𝕜] Z₂)) →ₗ[𝕜] WithLp 2 (Z₁ × Z₂) :=
  LinearMap.mk₂ 𝕜 (fun h t ↦ WithLp.toLp 2 (t.1 h.fst, t.2 h.snd))
    (fun _ _ _ ↦ by apply WithLp.ofLp_injective; ext <;> simp)
    (fun _ _ _ ↦ by apply WithLp.ofLp_injective; ext <;> simp)
    (fun _ _ _ ↦ by apply WithLp.ofLp_injective; ext <;> simp)
    (fun _ _ _ ↦ by apply WithLp.ofLp_injective; ext <;> simp)

private lemma norm_ex5DirectSumLinear_le (h : WithLp 2 (H₁ × H₂))
    (t : (H₁ →L[𝕜] Z₁) × (H₂ →L[𝕜] Z₂)) :
    ‖ex5DirectSumLinear h t‖ ≤ 1 * ‖h‖ * ‖t‖ := by
  have h1 : ‖t.1 h.fst‖ ≤ ‖t‖ * ‖h.fst‖ :=
    (t.1.le_opNorm h.fst).trans (mul_le_mul_of_nonneg_right (norm_fst_le t) (norm_nonneg _))
  have h2 : ‖t.2 h.snd‖ ≤ ‖t‖ * ‖h.snd‖ :=
    (t.2.le_opNorm h.snd).trans (mul_le_mul_of_nonneg_right (norm_snd_le t) (norm_nonneg _))
  have hsq : ‖ex5DirectSumLinear h t‖ ^ 2 ≤ (1 * ‖h‖ * ‖t‖) ^ 2 := by
    change ‖WithLp.toLp 2 (t.1 h.fst, t.2 h.snd)‖ ^ 2 ≤ (1 * ‖h‖ * ‖t‖) ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, mul_pow, one_pow, one_mul,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖t.1 h.fst‖ ^ 2 + ‖t.2 h.snd‖ ^ 2 ≤ (‖h.fst‖ ^ 2 + ‖h.snd‖ ^ 2) * ‖t‖ ^ 2
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Direct-sum operator-evaluation bilinear map
`b : (H₁ ⊕₂ H₂) × ((H₁ →L[𝕜] Z₁) × (H₂ →L[𝕜] Z₂)) → (Z₁ ⊕₂ Z₂)` sending
`((h₁, h₂), (t₁, t₂))` to `(t₁ h₁, t₂ h₂)`. -/
def ex5DirectSumBilinear :
    WithLp 2 (H₁ × H₂) →L[𝕜] ((H₁ →L[𝕜] Z₁) × (H₂ →L[𝕜] Z₂)) →L[𝕜] WithLp 2 (Z₁ × Z₂) :=
  mkBilinearCLM ex5DirectSumLinear 1 norm_ex5DirectSumLinear_le

@[simp, grind =] theorem ex5DirectSumBilinear_apply (h : WithLp 2 (H₁ × H₂))
    (t : (H₁ →L[𝕜] Z₁) × (H₂ →L[𝕜] Z₂)) :
    ex5DirectSumBilinear h t = WithLp.toLp 2 (t.1 h.fst, t.2 h.snd) := by
  rw [ex5DirectSumBilinear, mkBilinearCLM_apply]; rfl

/-- Norm bound `‖ex5DirectSumBilinear h t‖ ≤ ‖h‖ * ‖t‖`. -/
theorem norm_ex5DirectSumBilinear_le (h : WithLp 2 (H₁ × H₂))
    (t : (H₁ →L[𝕜] Z₁) × (H₂ →L[𝕜] Z₂)) :
    ‖ex5DirectSumBilinear h t‖ ≤ ‖h‖ * ‖t‖ := by
  simpa [ex5DirectSumBilinear, one_mul] using norm_ex5DirectSumLinear_le h t

/-- Orthogonal projection `K : Z₁ ⊕₂ Z₂ →L[𝕜] Z₁ ⊕₂ Z₂` onto the first summand
`(z₁, z₂) ↦ (z₁, 0)`. -/
def ex5ProjFirst : WithLp 2 (Z₁ × Z₂) →L[𝕜] WithLp 2 (Z₁ × Z₂) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2 (z.fst, 0)
      map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective; ext <;> simp
      map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective; ext <;> simp }
    1
    fun z ↦ by
      have hsq : ‖(WithLp.toLp 2 (z.fst, (0 : Z₂)) : WithLp 2 (Z₁ × Z₂))‖ ^ 2 ≤ (1 * ‖z‖) ^ 2 := by
        rw [one_mul, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        change ‖z.fst‖ ^ 2 + ‖(0 : Z₂)‖ ^ 2 ≤ ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        linarith [sq_nonneg ‖z.snd‖]
      exact le_of_sq_le_sq hsq (by positivity)

@[simp, grind =] theorem ex5ProjFirst_apply (z : WithLp 2 (Z₁ × Z₂)) :
    ex5ProjFirst (𝕜 := 𝕜) z = WithLp.toLp 2 (z.fst, 0) := by rfl

variable [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace Z₁] [CompleteSpace Z₂]

/-- Self-adjointness of `ex5ProjFirst`. -/
@[simp, grind =] theorem adjoint_ex5ProjFirst :
    (ex5ProjFirst : WithLp 2 (Z₁ × Z₂) →L[𝕜] WithLp 2 (Z₁ × Z₂)).adjoint = ex5ProjFirst := by
  ext1 z
  refine ext_inner_left 𝕜 fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ex5ProjFirst_apply, ex5ProjFirst_apply,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪w.fst, z.fst⟫_𝕜 + ⟪(0 : Z₂), z.snd⟫_𝕜 = ⟪w.fst, z.fst⟫_𝕜 + ⟪w.snd, (0 : Z₂)⟫_𝕜
  simp

/-- Squared-norm identity `‖ex5ProjFirst.adjoint z‖ ^ 2 = ‖z.fst‖ ^ 2`. -/
theorem norm_adjoint_ex5ProjFirst_sq (z : WithLp 2 (Z₁ × Z₂)) :
    ‖(ex5ProjFirst : WithLp 2 (Z₁ × Z₂) →L[𝕜] WithLp 2 (Z₁ × Z₂)).adjoint z‖ ^ 2 =
      ‖z.fst‖ ^ 2 := by
  rw [adjoint_ex5ProjFirst, ex5ProjFirst_apply, WithLp.prod_norm_sq_eq_of_L2]
  change ‖z.fst‖ ^ 2 + ‖(0 : Z₂)‖ ^ 2 = ‖z.fst‖ ^ 2
  simp

/-- Componentwise adjoint formula for the $b$-dual product of `ex5DirectSumBilinear`:
`bDual ex5DirectSumBilinear z (t₁, t₂) = (t₁.adjoint z.fst, t₂.adjoint z.snd)`. -/
@[simp, grind =] theorem bDual_ex5DirectSumBilinear (z : WithLp 2 (Z₁ × Z₂))
    (t : (H₁ →L[𝕜] Z₁) × (H₂ →L[𝕜] Z₂)) :
    bDual ex5DirectSumBilinear z t = WithLp.toLp 2 (t.1.adjoint z.fst, t.2.adjoint z.snd) := by
  refine (eq_bDual_iff_forall_inner_eq.mpr fun h ↦ ?_).symm
  rw [ex5DirectSumBilinear_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [ContinuousLinearMap.adjoint_inner_right]
  rfl

/-- Extending a generalized frame `t₁ : ι → (H₁ →L[𝕜] Z₁)` with bounds `(A₁, B₁)` by zero on the
second summand produces an `(A₁, B₁)`-`ex5ProjFirst`-$b$-frame for `Z₁ ⊕₂ Z₂`. -/
theorem isKBFrameWithBounds_ex5DirectSum {t₁ : ι → (H₁ →L[𝕜] Z₁)} {A₁ B₁ : ℝ}
    (hA₁ : 0 < A₁) (hAB : A₁ ≤ B₁)
    (ht₁ : ∀ z₁ : Z₁, Summable (fun i ↦ ‖(t₁ i).adjoint z₁‖ ^ 2) ∧
      A₁ * ‖z₁‖ ^ 2 ≤ (∑' i, ‖(t₁ i).adjoint z₁‖ ^ 2) ∧
      (∑' i, ‖(t₁ i).adjoint z₁‖ ^ 2) ≤ B₁ * ‖z₁‖ ^ 2) :
    IsKBFrameWithBounds ex5DirectSumBilinear ex5ProjFirst
      (fun i ↦ (t₁ i, (0 : H₂ →L[𝕜] Z₂))) A₁ B₁ := by
  rw [isKBFrameWithBounds_iff]
  refine ⟨hA₁, hAB, fun z ↦ ?_⟩
  have hnorm : ∀ i : ι,
      ‖bDual ex5DirectSumBilinear z (t₁ i, (0 : H₂ →L[𝕜] Z₂))‖ ^ 2 =
        ‖(t₁ i).adjoint z.fst‖ ^ 2 := fun i ↦ by
    rw [bDual_ex5DirectSumBilinear, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(t₁ i).adjoint z.fst‖ ^ 2 + ‖(0 : H₂ →L[𝕜] Z₂).adjoint z.snd‖ ^ 2 =
      ‖(t₁ i).adjoint z.fst‖ ^ 2
    simp
  simp_rw [hnorm, norm_adjoint_ex5ProjFirst_sq]
  obtain ⟨hsum, hlow, hupp⟩ := ht₁ z.fst
  refine ⟨hsum, hlow, hupp.trans ?_⟩
  have : 0 ≤ B₁ := hA₁.le.trans hAB
  rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [sq_nonneg ‖z.snd‖]

/-- Reformulation of `isKBFrameWithBounds_ex5DirectSum` directly from
`IsBFrameWithBounds ex5EvalBilinear t₁ A₁ B₁`. -/
theorem isKBFrameWithBounds_ex5DirectSum_of_isBFrameWithBounds {t₁ : ι → (H₁ →L[𝕜] Z₁)}
    {A₁ B₁ : ℝ} (ht₁ : IsBFrameWithBounds ex5EvalBilinear t₁ A₁ B₁) :
    IsKBFrameWithBounds ex5DirectSumBilinear ex5ProjFirst
      (fun i ↦ (t₁ i, (0 : H₂ →L[𝕜] Z₂))) A₁ B₁ := by
  rw [isBFrameWithBounds_iff] at ht₁
  simp_rw [bDual_ex5EvalBilinear] at ht₁
  exact isKBFrameWithBounds_ex5DirectSum ht₁.1 ht₁.2.1 ht₁.2.2

/-- When `Z₂` is nontrivial, `i ↦ (t₁ i, 0)` is never a $b$-frame for `Z₁ ⊕₂ Z₂`. -/
theorem not_isBFrame_ex5DirectSum [Nontrivial Z₂] (t₁ : ι → (H₁ →L[𝕜] Z₁)) :
    ¬ IsBFrame ex5DirectSumBilinear (fun i ↦ (t₁ i, (0 : H₂ →L[𝕜] Z₂))) := by
  rw [isBFrame_iff]
  rintro ⟨A, B₀, hframe⟩
  rw [isBFrameWithBounds_iff] at hframe
  obtain ⟨hA, -, hbounds⟩ := hframe
  obtain ⟨z₂, hz₂⟩ := exists_ne (0 : Z₂)
  let z : WithLp 2 (Z₁ × Z₂) := WithLp.toLp 2 (0, z₂)
  have hlow := (hbounds z).2.1
  have hb0 : ∀ i : ι, bDual ex5DirectSumBilinear z (t₁ i, (0 : H₂ →L[𝕜] Z₂)) = 0 := fun i ↦ by
    rw [bDual_ex5DirectSumBilinear]
    apply WithLp.ofLp_injective
    ext <;> simp [z]
  simp only [hb0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    tsum_zero] at hlow
  have hz_pos : 0 < ‖z‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change 0 < ‖(0 : Z₁)‖ ^ 2 + ‖z₂‖ ^ 2
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    exact sq_pos_of_pos (norm_pos_iff.mpr hz₂)
  linarith [mul_pos hA hz_pos]

end Example5

/-! ### Finite-dimensional $K$-$b$-frame on $\mathbb{R}^4$ and $\mathbb{C}^4$ -/

section Example6

private def ex6BilinearLinear {𝕜 : Type*} [RCLike 𝕜] :
    EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 4) :=
  LinearMap.mk₂ 𝕜
    (fun h x ↦ !₂[h 0 * (x 0 + x 1) + h 1 * (x 0 - x 1),
      h 0 * (-x 0 + x 1) + h 1 * (x 0 + x 1), h 2 * x 0, h 2 * x 1])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

private lemma norm_add_mul_sq_le {𝕜 : Type*} [RCLike 𝕜] (a b u v : 𝕜) :
    ‖a * u + b * v‖ ^ 2 ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  calc ‖a * u + b * v‖ ^ 2
      ≤ (‖a * u‖ + ‖b * v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ = (‖a‖ * ‖u‖ + ‖b‖ * ‖v‖) ^ 2 := by rw [norm_mul, norm_mul]
    _ ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
        nlinarith [sq_nonneg (‖a‖ * ‖v‖ - ‖b‖ * ‖u‖)]

private lemma norm_ex6BilinearLinear_le {𝕜 : Type*} [RCLike 𝕜]
    (h : EuclideanSpace 𝕜 (Fin 3)) (x : EuclideanSpace 𝕜 (Fin 2)) :
    ‖ex6BilinearLinear h x‖ ≤ 3 * ‖h‖ * ‖x‖ := by
  have hp : ‖x 0 + x 1‖ ^ 2 ≤ 2 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (by nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖)])
  have hm : ‖x 0 - x 1‖ ^ 2 ≤ 2 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      (by nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖)])
  have h10 : ‖-x 0 + x 1‖ = ‖x 0 - x 1‖ := by rw [← norm_neg (-x 0 + x 1)]; congr 1; ring
  have hc0 := norm_add_mul_sq_le (h 0) (h 1) (x 0 + x 1) (x 0 - x 1)
  have hc1 := norm_add_mul_sq_le (h 0) (h 1) (-x 0 + x 1) (x 0 + x 1)
  rw [h10, add_comm (‖x 0 - x 1‖ ^ 2)] at hc1
  have hsum01 : ‖h 0 * (x 0 + x 1) + h 1 * (x 0 - x 1)‖ ^ 2 +
      ‖h 0 * (-x 0 + x 1) + h 1 * (x 0 + x 1)‖ ^ 2 ≤
      8 * (‖h 0‖ ^ 2 + ‖h 1‖ ^ 2) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
    calc ‖h 0 * (x 0 + x 1) + h 1 * (x 0 - x 1)‖ ^ 2 +
          ‖h 0 * (-x 0 + x 1) + h 1 * (x 0 + x 1)‖ ^ 2
        ≤ 2 * ((‖h 0‖ ^ 2 + ‖h 1‖ ^ 2) * (‖x 0 + x 1‖ ^ 2 + ‖x 0 - x 1‖ ^ 2)) := by linarith
      _ ≤ 2 * ((‖h 0‖ ^ 2 + ‖h 1‖ ^ 2) * (4 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2))) := by gcongr; linarith
      _ = 8 * (‖h 0‖ ^ 2 + ‖h 1‖ ^ 2) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by ring
  have hsq : ‖ex6BilinearLinear h x‖ ^ 2 ≤ (3 * ‖h‖ * ‖x‖) ^ 2 := by
    rw [mul_pow, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [ex6BilinearLinear, LinearMap.mk₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, norm_mul, mul_pow]
    nlinarith [sq_nonneg ‖h 0‖, sq_nonneg ‖h 1‖, sq_nonneg ‖h 2‖, sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Bounded bilinear map `b : 𝕜^3 × 𝕜^2 → 𝕜^4` given by
`b(h, x) = (h₀(x₀ + x₁) + h₁(x₀ - x₁), h₀(-x₀ + x₁) + h₁(x₀ + x₁), h₂ x₀, h₂ x₁)`. -/
def ex6Bilinear {𝕜 : Type*} [RCLike 𝕜] :
    EuclideanSpace 𝕜 (Fin 3) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 4) :=
  mkBilinearCLM ex6BilinearLinear 3 norm_ex6BilinearLinear_le

@[simp, grind =] theorem ex6Bilinear_apply {𝕜 : Type*} [RCLike 𝕜]
    (h : EuclideanSpace 𝕜 (Fin 3)) (x : EuclideanSpace 𝕜 (Fin 2)) :
    ex6Bilinear h x =
      !₂[h 0 * (x 0 + x 1) + h 1 * (x 0 - x 1),
        h 0 * (-x 0 + x 1) + h 1 * (x 0 + x 1), h 2 * x 0, h 2 * x 1] := by
  rw [ex6Bilinear, mkBilinearCLM_apply]; rfl

/-- Exact real squared-norm identity
`‖ex6Bilinear h x‖ ^ 2 = 2(h₀^2 + h₁^2)(x₀^2 + x₁^2) + h₂^2(x₀^2 + x₁^2)` over `ℝ`. -/
theorem norm_ex6Bilinear_real_sq (h : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖ex6Bilinear h x‖ ^ 2 =
      2 * ((h 0) ^ 2 + (h 1) ^ 2) * ((x 0) ^ 2 + (x 1) ^ 2) +
        (h 2) ^ 2 * ((x 0) ^ 2 + (x 1) ^ 2) := by
  rw [ex6Bilinear_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Two-sided norm bounds `‖h‖ * ‖x‖ ≤ ‖ex6Bilinear h x‖ ≤ √2 * ‖h‖ * ‖x‖` over `ℝ`. -/
theorem norm_ex6Bilinear_bounds (h : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖h‖ * ‖x‖ ≤ ‖ex6Bilinear h x‖ ∧ ‖ex6Bilinear h x‖ ≤ Real.sqrt 2 * ‖h‖ * ‖x‖ := by
  have hlow_sq : (‖h‖ * ‖x‖) ^ 2 ≤ ‖ex6Bilinear h x‖ ^ 2 := by
    rw [mul_pow, norm_ex6Bilinear_real_sq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    nlinarith [sq_nonneg (h 0), sq_nonneg (h 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  have hupp_sq : ‖ex6Bilinear h x‖ ^ 2 ≤ (Real.sqrt 2 * ‖h‖ * ‖x‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), norm_ex6Bilinear_real_sq,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_two]
    nlinarith [sq_nonneg (h 2), sq_nonneg (x 0), sq_nonneg (x 1)]
  exact ⟨le_of_sq_le_sq hlow_sq (norm_nonneg _), le_of_sq_le_sq hupp_sq (by positivity)⟩

/-- Surjectivity `Set.range (fun p ↦ ex6Bilinear p.1 p.2) = Set.univ` (`ran(b) = ℝ^4`) over `ℝ`. -/
theorem surjective_ex6Bilinear :
    Function.Surjective
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦ ex6Bilinear p.1 p.2) := by
  intro z
  by_cases hz23 : z 2 = 0 ∧ z 3 = 0
  · refine ⟨(!₂[(z 0 - z 1) / 2, (z 0 + z 1) / 2, 0], !₂[1, 0]), ?_⟩
    ext i; fin_cases i <;> simp [hz23.1, hz23.2] <;> ring
  · have hpos : 0 < (z 2) ^ 2 + (z 3) ^ 2 := by
      by_contra hle; push Not at hle
      exact hz23 ⟨by nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)],
        by nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]⟩
    let d : ℝ := 2 * ((z 2) ^ 2 + (z 3) ^ 2)
    have hd : d ≠ 0 := by positivity
    let h₀ : ℝ := ((z 2 + z 3) * z 0 + (-z 2 + z 3) * z 1) / d
    let h₁ : ℝ := ((z 2 - z 3) * z 0 + (z 2 + z 3) * z 1) / d
    refine ⟨(!₂[h₀, h₁, 1], !₂[z 2, z 3]), ?_⟩
    ext i; fin_cases i
    · simp [ex6Bilinear_apply, h₀, h₁]; field_simp [hd]; ring
    · simp [ex6Bilinear_apply, h₀, h₁]; field_simp [hd]; ring
    · simp
    · simp

/-- Explicit formula for the $b$-dual product of `ex6Bilinear` over any `[RCLike 𝕜]`. -/
@[simp, grind =] theorem bDual_ex6Bilinear {𝕜 : Type*} [RCLike 𝕜]
    (z : EuclideanSpace 𝕜 (Fin 4)) (x : EuclideanSpace 𝕜 (Fin 2)) :
    bDual ex6Bilinear z x =
      !₂[star (x 0 + x 1) * z 0 + star (-x 0 + x 1) * z 1,
        star (x 0 - x 1) * z 0 + star (x 0 + x 1) * z 1,
        star (x 0) * z 2 + star (x 1) * z 3] := by
  refine (eq_bDual_iff_forall_inner_eq.mpr fun h ↦ ?_).symm
  rw [ex6Bilinear_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply,
    map_add, map_sub, map_neg, map_mul, star_add, star_sub, star_neg, starRingEnd_apply]
  ring

/-- The singleton sequence `x₀ = f₀ + f₁ = (1, 1)` in `𝕜^2`. -/
def ex6Family {𝕜 : Type*} [RCLike 𝕜] : Fin 1 → EuclideanSpace 𝕜 (Fin 2) := fun _ ↦ !₂[1, 1]

@[simp, grind =] theorem ex6Family_apply {𝕜 : Type*} [RCLike 𝕜] (i : Fin 1) :
    ex6Family i = !₂[(1 : 𝕜), 1] := by rfl

/-- Evaluation of `bDual ex6Bilinear z (ex6Family i) = (2 z₀, 2 z₁, z₂ + z₃)`. -/
@[grind =] theorem bDual_ex6Bilinear_ex6Family {𝕜 : Type*} [RCLike 𝕜]
    (z : EuclideanSpace 𝕜 (Fin 4)) (i : Fin 1) :
    bDual ex6Bilinear z (ex6Family i) = !₂[2 * z 0, 2 * z 1, z 2 + z 3] := by
  rw [ex6Family_apply, bDual_ex6Bilinear]
  ext j; fin_cases j <;> simp [two_mul, add_mul]

/-- Orthogonal projection `K : 𝕜^4 →L[𝕜] 𝕜^4` onto `𝕜 u₀ ⊕ 𝕜 u₁` sending
`(z₀, z₁, z₂, z₃)` to `(z₀, z₁, 0, 0)`. -/
def ex6Proj {𝕜 : Type*} [RCLike 𝕜] : EuclideanSpace 𝕜 (Fin 4) →L[𝕜] EuclideanSpace 𝕜 (Fin 4) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ !₂[z 0, z 1, 0, 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
    1
    fun z ↦ by
      have hsq : ‖(!₂[z 0, z 1, 0, 0] : EuclideanSpace 𝕜 (Fin 4))‖ ^ 2 ≤ (1 * ‖z‖) ^ 2 := by
        rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_four]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        nlinarith [sq_nonneg ‖z 2‖, sq_nonneg ‖z 3‖]
      exact le_of_sq_le_sq hsq (by positivity)

@[simp, grind =] theorem ex6Proj_apply {𝕜 : Type*} [RCLike 𝕜] (z : EuclideanSpace 𝕜 (Fin 4)) :
    ex6Proj z = !₂[z 0, z 1, 0, 0] := by rfl

/-- Self-adjointness of `ex6Proj`. -/
@[simp, grind =] theorem adjoint_ex6Proj {𝕜 : Type*} [RCLike 𝕜] :
    (ex6Proj : EuclideanSpace 𝕜 (Fin 4) →L[𝕜] EuclideanSpace 𝕜 (Fin 4)).adjoint = ex6Proj := by
  ext1 z
  refine ext_inner_left 𝕜 fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ex6Proj_apply, ex6Proj_apply,
    PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  simp

private lemma norm_bDual_ex6Family_sq_bounds {𝕜 : Type*} [RCLike 𝕜]
    (z : EuclideanSpace 𝕜 (Fin 4)) :
    ‖(ex6Proj : EuclideanSpace 𝕜 (Fin 4) →L[𝕜] EuclideanSpace 𝕜 (Fin 4)).adjoint z‖ ^ 2 ≤
        ‖bDual ex6Bilinear z (ex6Family 0)‖ ^ 2 ∧
      ‖bDual ex6Bilinear z (ex6Family 0)‖ ^ 2 ≤ 4 * ‖z‖ ^ 2 := by
  rw [adjoint_ex6Proj, ex6Proj_apply, bDual_ex6Bilinear_ex6Family,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, norm_mul, RCLike.norm_ofNat,
    mul_pow]
  have h23 : ‖z 2 + z 3‖ ^ 2 ≤ 2 * (‖z 2‖ ^ 2 + ‖z 3‖ ^ 2) := by
    calc ‖z 2 + z 3‖ ^ 2 ≤ (‖z 2‖ + ‖z 3‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ 2 * (‖z 2‖ ^ 2 + ‖z 3‖ ^ 2) := by nlinarith [sq_nonneg (‖z 2‖ - ‖z 3‖)]
  exact ⟨by nlinarith [sq_nonneg ‖z 0‖, sq_nonneg ‖z 1‖, sq_nonneg ‖z 2 + z 3‖],
    by nlinarith [sq_nonneg ‖z 2‖, sq_nonneg ‖z 3‖]⟩

/-- The singleton family `ex6Family` is `4`-$b$-Besselian in `𝕜^4` over any `[RCLike 𝕜]`. -/
theorem isBBesselWithBound_ex6Family {𝕜 : Type*} [RCLike 𝕜] :
    IsBBesselWithBound (ex6Bilinear (𝕜 := 𝕜)) (ex6Family (𝕜 := 𝕜)) 4 := by
  rw [isBBesselWithBound_iff]
  refine ⟨by norm_num, fun z ↦ ⟨hasSum_fintype _ |>.summable, ?_⟩⟩
  rw [tsum_fintype, Fin.sum_univ_one]
  exact (norm_bDual_ex6Family_sq_bounds z).2

/-- Over any `[RCLike 𝕜]` (including both `ℝ` and `ℂ`), `ex6Family` is a
`(1, 4)`-`ex6Proj`-$b$-frame for `𝕜^4`. -/
theorem isKBFrameWithBounds_ex6Family {𝕜 : Type*} [RCLike 𝕜] :
    IsKBFrameWithBounds (ex6Bilinear (𝕜 := 𝕜)) (ex6Proj (𝕜 := 𝕜)) (ex6Family (𝕜 := 𝕜)) 1 4 := by
  rw [isKBFrameWithBounds_iff]
  refine ⟨by norm_num, by norm_num, fun z ↦ ⟨hasSum_fintype _ |>.summable, ?_, ?_⟩⟩
  · rw [tsum_fintype, Fin.sum_univ_one, one_mul]
    exact (norm_bDual_ex6Family_sq_bounds z).1
  · rw [tsum_fintype, Fin.sum_univ_one]
    exact (norm_bDual_ex6Family_sq_bounds z).2

/-- Over any `[RCLike 𝕜]`, `ex6Family` is not a $b$-frame for `𝕜^4` because
`z = (0, 0, 1, -1) ≠ 0` satisfies `bDual ex6Bilinear z (ex6Family 0) = 0`. -/
theorem not_isBFrame_ex6Family {𝕜 : Type*} [RCLike 𝕜] :
    ¬ IsBFrame (ex6Bilinear (𝕜 := 𝕜)) (ex6Family (𝕜 := 𝕜)) := by
  rw [isBFrame_iff]
  rintro ⟨A, B₀, hframe⟩
  rw [isBFrameWithBounds_iff] at hframe
  obtain ⟨hA, -, hbounds⟩ := hframe
  let z : EuclideanSpace 𝕜 (Fin 4) := !₂[0, 0, 1, -1]
  have hlow := (hbounds z).2.1
  rw [tsum_fintype, Fin.sum_univ_one, bDual_ex6Bilinear_ex6Family] at hlow
  have hb0 : (!₂[2 * z 0, 2 * z 1, z 2 + z 3] : EuclideanSpace 𝕜 (Fin 3)) = 0 := by
    ext j; fin_cases j <;> simp [z]
  rw [hb0, norm_zero, zero_pow two_ne_zero] at hlow
  have hz_pos : 0 < ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [z]
  linarith [mul_pos hA hz_pos]

end Example6

end Papers.arxiv_2303_16057
