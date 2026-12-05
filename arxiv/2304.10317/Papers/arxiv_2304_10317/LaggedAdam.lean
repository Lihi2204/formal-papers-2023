module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Kumar Danisetty, Santhosh Reddy
   Mylaram, Pawan Kumar, "Adaptive Consensus Optimization Method for GANs", arXiv:2304.10317
   (v1), https://arxiv.org/abs/2304.10317v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10317.GameFoundations
public import Papers.arxiv_2304_10317.LaggedAcom
public import Papers.arxiv_2304_10317.TaylorAndSpectrum
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# State-Lagged ACOM-ADAM Dynamics (`Δx = x_t - x_{t-1}`, `Δy = y_t - y_{t-1}`)

Formalizes the true state-lagged fixed-point map for Section 3.1.2 (ACOM-ADAM) of S. K. Danisetty,
S. R. Mylaram, and P. Kumar (*Adaptive Consensus Optimization Method for GANs*,
`arXiv:2304.10317v1`) when the previous iterate `(x_{t-1}, y_{t-1})` is tracked in the state
(`Δx = x - xPrev`, `Δy = y - yPrev`) matching Eqs. `\eqref{updatex}`–`\eqref{updatey}` and
Algorithm 1.

## Main declarations

- `LaggedAdamIterate`, `laggedAdamDomain`, `isOpen_laggedAdamDomain`, `zero_mem_laggedAdamDomain`,
  `acomLaggedAdamMap`, `acomLaggedAdamMap_isFixedPt_iff`, `laggedAdamLinearEquiv`,
  `acomLaggedAdamMomentumBlock`, `acomLaggedAdamJacobian`,
  `hasFDerivAt_acomLaggedAdamMap_at_stationary`, `acomLaggedAdam_local_convergence_of_lyapunov`,
  `acomLaggedAdam_dampedBilinear_witness`.

## Source correspondence

- `paper_arxiv.tex:139-146, 245-369, 428-447`: state-lagged ACOM-ADAM dynamics, true stationary
  linearization `acomLaggedAdamJacobian`, and Lyapunov-based convergence + witness.

## Formalization Notes

- `paper_arxiv.tex:245-369`: analyzing `F` solely on `(x, y, m_x, m_y, v_x, v_y)` with
  `Δx = 0, Δy = 0` drops the state-dependent ACOM Hessian term `D_{xx}^2 f (x_t - x_{t-1})`.
  Including `(x_{t-1}, y_{t-1})` yields the eight-component state `LaggedAdamIterate` and true
  stationary Jacobian `acomLaggedAdamJacobian`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2304_10317

open Matrix Filter Asymptotics GameTheory Dynamics
open scoped Topology Gradient

private lemma lagged_vec_eq_zero_iff {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    twoPlayerVectorField f g (x, y) = 0 ↔ gradXVec f x y = 0 ∧ gradYVec g x y = 0 := by
  rw [Prod.ext_iff, twoPlayerVectorField_fst, twoPlayerVectorField_snd, gradXVec_def, gradYVec_def]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨by simp [hx], by simp [hy]⟩,
    fun ⟨hx, hy⟩ ↦ ⟨WithLp.ofLp_injective 2 hx, WithLp.ofLp_injective 2 hy⟩⟩

private lemma fderiv_snd_neg_eq {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (x, y)) :
    fderiv ℝ (fderiv ℝ fun p ↦ -f p) (x, y) = -fderiv ℝ (fderiv ℝ f) (x, y) := by
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ f) (x, y) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heq : (fderiv ℝ fun p ↦ -f p) = -fderiv ℝ f := funext fun _ ↦ fderiv_neg
  rw [heq, hdiff2.hasFDerivAt.neg.fderiv]

private lemma hessianXY_neg {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (x, y)) :
    GameTheory.hessianXY (fun p ↦ -f p) x y = -GameTheory.hessianXY f x y := by
  ext i j; simp [GameTheory.hessianXY_apply, fderiv_snd_neg_eq hf]

private lemma hessianYX_neg {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (x, y)) :
    hessianYX (fun p ↦ -f p) x y = -hessianYX f x y := by
  ext j i; simp [hessianYX_apply, fderiv_snd_neg_eq hf]

private lemma hessianYY_neg {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (x, y)) :
    GameTheory.hessianYY (fun p ↦ -f p) x y = -GameTheory.hessianYY f x y := by
  ext j l
  simp only [GameTheory.hessianYY_def, Optimization.hessianMatrix_apply, Matrix.neg_apply]
  have hslice : ContDiffAt ℝ 2 (fun y' ↦ f (x, y')) y :=
    hf.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ fun y' ↦ f (x, y')) y :=
    (hslice.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heq : (fderiv ℝ fun y' ↦ -f (x, y')) = -fderiv ℝ fun y' ↦ f (x, y') :=
    funext fun _ ↦ fderiv_neg
  rw [heq, hdiff.hasFDerivAt.neg.fderiv]
  rfl

private lemma dampedBilinear_zeroSum_derivs :
    let f := GameTheory.dampedBilinearPayoff
    ContDiff ℝ ⊤ f ∧ twoPlayerVectorField f (fun p ↦ -f p) (0, 0) = 0 ∧
      GameTheory.hessianXX f 0 0 = -1 ∧ GameTheory.hessianYY f 0 0 = 1 ∧
      GameTheory.hessianXY f 0 0 = 1 ∧ hessianYX f 0 0 = 1 := by
  let f := GameTheory.dampedBilinearPayoff
  let e₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let L₁ :=
    e₀.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
  let L₂ :=
    e₀.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
  let H := (-L₁ + L₂).smulRight L₁ + (L₁ + L₂).smulRight L₂
  have hf_eq : f = fun p ↦ -(1 / 2 : ℝ) * (L₁ p) ^ 2 + L₁ p * L₂ p +
      (1 / 2 : ℝ) * (L₂ p) ^ 2 := by
    ext p; simp [f, L₁, L₂, e₀, GameTheory.dampedBilinearPayoff_def]
  have hCinf : ContDiff ℝ ⊤ f := by rw [hf_eq]; fun_prop
  have hC2 : ContDiffAt ℝ 2 f (0, 0) := (hCinf.of_le le_top).contDiffAt
  have hfd2 : fderiv ℝ (fderiv ℝ f) (0, 0) = H := by
    rw [show fderiv ℝ f = H from funext fun p ↦ (by
      rw [hf_eq]
      exact (((((L₁.hasFDerivAt (x := p)).pow 2).const_mul (-(1 / 2 : ℝ))).add
        ((L₁.hasFDerivAt (x := p)).mul (L₂.hasFDerivAt (x := p)))).add
        (((L₂.hasFDerivAt (x := p)).pow 2).const_mul (1 / 2 : ℝ))).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [H, L₁, L₂, e₀]; ring) |>.fderiv)]
    exact H.hasFDerivAt.fderiv
  have hxx : GameTheory.hessianXX f 0 0 = -1 := by
    ext i k; fin_cases i; fin_cases k
    simpa [hfd2, H, L₁, L₂, e₀] using
      (gradXVec_fderiv_apply hC2 0 (EuclideanSpace.single 0 1, 0)).symm
  have hyy : GameTheory.hessianYY f 0 0 = 1 := by
    ext j l; fin_cases j; fin_cases l
    simpa [hfd2, H, L₁, L₂, e₀] using
      (gradYVec_fderiv_apply hC2 0 (0, EuclideanSpace.single 0 1)).symm
  have hxy : GameTheory.hessianXY f 0 0 = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [GameTheory.hessianXY_apply, hfd2, H, L₁, L₂, e₀]
  have hyx : hessianYX f 0 0 = 1 := by
    rw [hessianYX_eq_transpose_hessianXY hC2, hxy, Matrix.transpose_one]
  have hv0 : twoPlayerVectorField f (fun p ↦ -f p) (0, 0) = 0 := by
    have hfx0 : fderiv ℝ (fun x' ↦ f (x', (0 : EuclideanSpace ℝ (Fin 1)))) 0 = 0 :=
      ((((e₀.hasFDerivAt (x := 0)).pow 2).const_mul (-(1 / 2 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by
          simp [f, e₀, GameTheory.dampedBilinearPayoff_def])).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [e₀]) |>.fderiv
    have hfy0 : fderiv ℝ (fun y' ↦ f ((0 : EuclideanSpace ℝ (Fin 1)), y')) 0 = 0 :=
      ((((e₀.hasFDerivAt (x := 0)).pow 2).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by
          simp [f, e₀, GameTheory.dampedBilinearPayoff_def])).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [e₀]) |>.fderiv
    rw [twoPlayerVectorField_zeroSum]
    exact Prod.ext (by simp [GameTheory.zeroSumVectorField_fst, gradient, hfx0])
      (by simp [GameTheory.zeroSumVectorField_snd, gradient, hfy0])
  exact ⟨hCinf, hv0, hxx, hyy, hxy, hyx⟩

/-- Eight-component state `(x, y, xPrev, yPrev, m_x, m_y, v_x, v_y)` of state-lagged ACOM-ADAM.
-/
abbrev LaggedAdamIterate (m n : ℕ) :=
  EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
    EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)

/-- Positivity domain `{ q | (∀ i, 0 < v_x i + ε) ∧ (∀ j, 0 < v_y j + ε) }` of `acomLaggedAdamMap`.
-/
def laggedAdamDomain (m n : ℕ) (ε : ℝ) : Set (LaggedAdamIterate m n) :=
  { q | (∀ i : Fin m, 0 < q.2.2.2.2.2.2.1 i + ε) ∧ (∀ j : Fin n, 0 < q.2.2.2.2.2.2.2 j + ε) }

theorem laggedAdamDomain_def (m n : ℕ) (ε : ℝ) :
    laggedAdamDomain m n ε =
      { q | (∀ i : Fin m, 0 < q.2.2.2.2.2.2.1 i + ε) ∧
        (∀ j : Fin n, 0 < q.2.2.2.2.2.2.2 j + ε) } := by rfl

@[simp] theorem mem_laggedAdamDomain_iff {m n : ℕ} {ε : ℝ} {q : LaggedAdamIterate m n} :
    q ∈ laggedAdamDomain m n ε ↔
      (∀ i : Fin m, 0 < q.2.2.2.2.2.2.1 i + ε) ∧
        (∀ j : Fin n, 0 < q.2.2.2.2.2.2.2 j + ε) := by rfl

/-- `laggedAdamDomain m n ε` is an open subset of `LaggedAdamIterate m n`. -/
theorem isOpen_laggedAdamDomain (m n : ℕ) (ε : ℝ) : IsOpen (laggedAdamDomain m n ε) := by
  rw [show laggedAdamDomain m n ε =
      (⋂ i : Fin m, { q : LaggedAdamIterate m n | 0 < q.2.2.2.2.2.2.1 i + ε }) ∩
        (⋂ j : Fin n, { q : LaggedAdamIterate m n | 0 < q.2.2.2.2.2.2.2 j + ε }) by ext; simp]
  exact (isOpen_iInter_of_finite fun _ ↦ isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_iInter_of_finite fun _ ↦ isOpen_lt continuous_const (by fun_prop))

private lemma stationary_mem_laggedAdamDomain {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ((x, y, x, y, 0, 0, 0, 0) : LaggedAdamIterate m n) ∈ laggedAdamDomain m n ε :=
  ⟨fun _ ↦ by simpa using hε, fun _ ↦ by simpa using hε⟩

/-- For `0 < ε`, the origin `0 : LaggedAdamIterate m n` lies in `laggedAdamDomain m n ε`. -/
theorem zero_mem_laggedAdamDomain {m n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (0 : LaggedAdamIterate m n) ∈ laggedAdamDomain m n ε :=
  stationary_mem_laggedAdamDomain 0 0 hε

/-- State-lagged ACOM-ADAM update map `F(x, y, xPrev, yPrev, m_x, m_y, v_x, v_y)` using
state-dependent increments `Δx = x - xPrev` and `Δy = y - yPrev`. -/
noncomputable def acomLaggedAdamMap {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (h β₁ β₂ ε : ℝ) (q : LaggedAdamIterate m n) : LaggedAdamIterate m n :=
  let Δx := (q.1 - q.2.2.1).ofLp
  let Δy := (q.2.1 - q.2.2.2.1).ofLp
  (q.1 + WithLp.toLp 2 (fun i ↦ h * q.2.2.2.2.1 i / Real.sqrt (q.2.2.2.2.2.2.1 i + ε)),
    q.2.1 + WithLp.toLp 2 (fun j ↦ h * q.2.2.2.2.2.1 j / Real.sqrt (q.2.2.2.2.2.2.2 j + ε)),
    q.1, q.2.1,
    fun i ↦ (1 - β₁) * q.2.2.2.2.1 i + β₁ * acomGradUpdateX f q.1 q.2.1 Δx i,
    fun j ↦ (1 - β₁) * q.2.2.2.2.2.1 j + β₁ * acomGradUpdateY g q.1 q.2.1 Δy j,
    fun i ↦ (1 - β₂) * q.2.2.2.2.2.2.1 i + β₂ * (acomGradUpdateX f q.1 q.2.1 Δx i) ^ 2,
    fun j ↦ (1 - β₂) * q.2.2.2.2.2.2.2 j + β₂ * (acomGradUpdateY g q.1 q.2.1 Δy j) ^ 2)

section LaggedAdamSimp
variable {m n : ℕ} (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
  (h β₁ β₂ ε : ℝ) (q : LaggedAdamIterate m n)
@[simp] theorem acomLaggedAdamMap_x : (acomLaggedAdamMap f g h β₁ β₂ ε q).1 =
    q.1 + WithLp.toLp 2 (fun i ↦ h * q.2.2.2.2.1 i / Real.sqrt (q.2.2.2.2.2.2.1 i + ε)) := by rfl
@[simp] theorem acomLaggedAdamMap_y : (acomLaggedAdamMap f g h β₁ β₂ ε q).2.1 =
    q.2.1 + WithLp.toLp 2 (fun j ↦ h * q.2.2.2.2.2.1 j / Real.sqrt (q.2.2.2.2.2.2.2 j + ε)) := by
  rfl
@[simp] theorem acomLaggedAdamMap_xPrev : (acomLaggedAdamMap f g h β₁ β₂ ε q).2.2.1 = q.1 := by
  rfl
@[simp] theorem acomLaggedAdamMap_yPrev :
    (acomLaggedAdamMap f g h β₁ β₂ ε q).2.2.2.1 = q.2.1 := by rfl
@[simp] theorem acomLaggedAdamMap_mx (i : Fin m) :
    (acomLaggedAdamMap f g h β₁ β₂ ε q).2.2.2.2.1 i =
      (1 - β₁) * q.2.2.2.2.1 i + β₁ * acomGradUpdateX f q.1 q.2.1 (q.1 - q.2.2.1).ofLp i := by
  rfl
@[simp] theorem acomLaggedAdamMap_my (j : Fin n) :
    (acomLaggedAdamMap f g h β₁ β₂ ε q).2.2.2.2.2.1 j =
      (1 - β₁) * q.2.2.2.2.2.1 j + β₁ * acomGradUpdateY g q.1 q.2.1 (q.2.1 - q.2.2.2.1).ofLp j :=
  by rfl
@[simp] theorem acomLaggedAdamMap_vx (i : Fin m) :
    (acomLaggedAdamMap f g h β₁ β₂ ε q).2.2.2.2.2.2.1 i =
      (1 - β₂) * q.2.2.2.2.2.2.1 i +
        β₂ * (acomGradUpdateX f q.1 q.2.1 (q.1 - q.2.2.1).ofLp i) ^ 2 := by rfl
@[simp] theorem acomLaggedAdamMap_vy (j : Fin n) :
    (acomLaggedAdamMap f g h β₁ β₂ ε q).2.2.2.2.2.2.2 j =
      (1 - β₂) * q.2.2.2.2.2.2.2 j +
        β₂ * (acomGradUpdateY g q.1 q.2.1 (q.2.1 - q.2.2.2.1).ofLp j) ^ 2 := by rfl
end LaggedAdamSimp

/-- Fixed-point characterization of `acomLaggedAdamMap` on `laggedAdamDomain m n ε`: when `h ≠ 0`,
`0 < β₁`, and `0 < β₂`, fixed points are precisely `(x, y, x, y, 0, 0, 0, 0)` with
`twoPlayerVectorField f g (x, y) = 0`. -/
theorem acomLaggedAdamMap_isFixedPt_iff {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    {h β₁ β₂ ε : ℝ} (hh : h ≠ 0) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    {q : LaggedAdamIterate m n} (hq : q ∈ laggedAdamDomain m n ε) :
    Function.IsFixedPt (acomLaggedAdamMap f g h β₁ β₂ ε) q ↔
      twoPlayerVectorField f g (q.1, q.2.1) = 0 ∧
        q.2.2.1 = q.1 ∧ q.2.2.2.1 = q.2.1 ∧
        q.2.2.2.2.1 = 0 ∧ q.2.2.2.2.2.1 = 0 ∧
        q.2.2.2.2.2.2.1 = 0 ∧ q.2.2.2.2.2.2.2 = 0 := by
  rw [mem_laggedAdamDomain_iff] at hq
  refine ⟨fun hfix ↦ ?_, fun ⟨hv0, hxP, hyP, hmx, hmy, hvx, hvy⟩ ↦ ?_⟩
  · have hxP : q.2.2.1 = q.1 :=
      (congrArg (fun r : LaggedAdamIterate m n ↦ r.2.2.1) hfix).symm
    have hyP : q.2.2.2.1 = q.2.1 :=
      (congrArg (fun r : LaggedAdamIterate m n ↦ r.2.2.2.1) hfix).symm
    have hmul0 {a b : ℝ} (ha : a ≠ 0) (hm : a * b = 0) : b = 0 :=
      (mul_eq_zero.mp hm).resolve_left ha
    have hmx : q.2.2.2.2.1 = 0 := funext fun i ↦ hmul0 hh <| (div_eq_zero_iff.mp <|
      add_eq_left.mp <| congrArg (fun r : LaggedAdamIterate m n ↦ r.1.ofLp i) hfix).resolve_right
        (Real.sqrt_pos.mpr (hq.1 i)).ne'
    have hmy : q.2.2.2.2.2.1 = 0 := funext fun j ↦ hmul0 hh <| (div_eq_zero_iff.mp <|
      add_eq_left.mp <| congrArg (fun r : LaggedAdamIterate m n ↦ r.2.1.ofLp j) hfix).resolve_right
        (Real.sqrt_pos.mpr (hq.2 j)).ne'
    have hgx : gradXVec f q.1 q.2.1 = 0 := funext fun i ↦ hmul0 hβ₁.ne' <| by
      have hi := congrArg (fun r : LaggedAdamIterate m n ↦ r.2.2.2.2.1 i) hfix
      simp only [acomLaggedAdamMap_mx, hxP, sub_self, WithLp.ofLp_zero, acomGradUpdateX_zero,
        hmx, Pi.zero_apply] at hi
      linarith
    have hgy : gradYVec g q.1 q.2.1 = 0 := funext fun j ↦ hmul0 hβ₁.ne' <| by
      have hj := congrArg (fun r : LaggedAdamIterate m n ↦ r.2.2.2.2.2.1 j) hfix
      simp only [acomLaggedAdamMap_my, hyP, sub_self, WithLp.ofLp_zero, acomGradUpdateY_zero,
        hmy, Pi.zero_apply] at hj
      linarith
    have hvx : q.2.2.2.2.2.2.1 = 0 := funext fun i ↦ hmul0 hβ₂.ne' <| by
      have hi := congrArg (fun r : LaggedAdamIterate m n ↦ r.2.2.2.2.2.2.1 i) hfix
      simp only [acomLaggedAdamMap_vx, hxP, sub_self, WithLp.ofLp_zero, acomGradUpdateX_zero,
        hgx, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero] at hi
      linarith
    have hvy : q.2.2.2.2.2.2.2 = 0 := funext fun j ↦ hmul0 hβ₂.ne' <| by
      have hj := congrArg (fun r : LaggedAdamIterate m n ↦ r.2.2.2.2.2.2.2 j) hfix
      simp only [acomLaggedAdamMap_vy, hyP, sub_self, WithLp.ofLp_zero, acomGradUpdateY_zero,
        hgy, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero] at hj
      linarith
    exact ⟨(lagged_vec_eq_zero_iff f g q.1 q.2.1).mpr ⟨hgx, hgy⟩,
      hxP, hyP, hmx, hmy, hvx, hvy⟩
  · rcases (lagged_vec_eq_zero_iff f g q.1 q.2.1).mp hv0 with ⟨hgx, hgy⟩
    have hgx' : ∀ i, gradXVec f q.1 q.2.1 i = 0 := fun i ↦ congrFun hgx i
    have hgy' : ∀ j, gradYVec g q.1 q.2.1 j = 0 := fun j ↦ congrFun hgy j
    rcases q with ⟨x, y, xP, yP, mx, my, vx, vy⟩
    dsimp only at hxP hyP hmx hmy hvx hvy hgx' hgy'
    subst hxP hyP hmx hmy hvx hvy
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_
      (Prod.ext ?_ ?_))))))
    · ext i; simp only [acomLaggedAdamMap_x, WithLp.ofLp_add, Pi.add_apply, Pi.zero_apply,
        mul_zero, zero_div, add_zero]
    · ext j; simp only [acomLaggedAdamMap_y, WithLp.ofLp_add, Pi.add_apply, Pi.zero_apply,
        mul_zero, zero_div, add_zero]
    · ext i; simp only [acomLaggedAdamMap_mx, sub_self, WithLp.ofLp_zero, acomGradUpdateX_zero,
        hgx', mul_zero, add_zero, Pi.zero_apply]
    · ext j; simp only [acomLaggedAdamMap_my, sub_self, WithLp.ofLp_zero, acomGradUpdateY_zero,
        hgy', mul_zero, add_zero, Pi.zero_apply]
    · ext i; simp only [acomLaggedAdamMap_vx, sub_self, WithLp.ofLp_zero, acomGradUpdateX_zero,
        hgx', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
        Pi.zero_apply]
    · ext j; simp only [acomLaggedAdamMap_vy, sub_self, WithLp.ofLp_zero, acomGradUpdateY_zero,
        hgy', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
        Pi.zero_apply]

/-- Canonical linear equivalence flattening `LaggedAdamIterate m n` onto block coordinates
`(((x, y), (xPrev, yPrev), (m_x, m_y)), (v_x, v_y))`. -/
def laggedAdamLinearEquiv (m n : ℕ) : LaggedAdamIterate m n ≃ₗ[ℝ]
    (((((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) ⊕ (Fin m ⊕ Fin n)) ⊕ (Fin m ⊕ Fin n)) → ℝ) where
  toFun q := Sum.elim (Sum.elim (Sum.elim (Sum.elim q.1.ofLp q.2.1.ofLp)
    (Sum.elim q.2.2.1.ofLp q.2.2.2.1.ofLp)) (Sum.elim q.2.2.2.2.1 q.2.2.2.2.2.1))
    (Sum.elim q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2)
  invFun w := (WithLp.toLp 2 (w ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl),
    WithLp.toLp 2 (w ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr),
    WithLp.toLp 2 (w ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr ∘ Sum.inl),
    WithLp.toLp 2 (w ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr ∘ Sum.inr),
    w ∘ Sum.inl ∘ Sum.inr ∘ Sum.inl, w ∘ Sum.inl ∘ Sum.inr ∘ Sum.inr,
    w ∘ Sum.inr ∘ Sum.inl, w ∘ Sum.inr ∘ Sum.inr)
  map_add' _ _ := by ext ((((_ | _) | (_ | _)) | (_ | _)) | (_ | _)) <;> rfl
  map_smul' _ _ := by ext ((((_ | _) | (_ | _)) | (_ | _)) | (_ | _)) <;> rfl
  left_inv q := by rcases q with ⟨_, _, _, _, _, _, _, _⟩; rfl
  right_inv _ := by ext ((((_ | _) | (_ | _)) | (_ | _)) | (_ | _)) <;> rfl

theorem laggedAdamLinearEquiv_apply {m n : ℕ} (q : LaggedAdamIterate m n) :
    laggedAdamLinearEquiv m n q =
      Sum.elim (Sum.elim (Sum.elim (Sum.elim q.1.ofLp q.2.1.ofLp)
        (Sum.elim q.2.2.1.ofLp q.2.2.2.1.ofLp)) (Sum.elim q.2.2.2.2.1 q.2.2.2.2.2.1))
        (Sum.elim q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2) := by rfl

/-- Stationary `((x, y), (xPrev, yPrev), (m_x, m_y))` momentum submatrix of `acomLaggedAdamMap`.
-/
noncomputable def acomLaggedAdamMomentumBlock {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (h β₁ ε : ℝ) (xbar : EuclideanSpace ℝ (Fin m)) (ybar : EuclideanSpace ℝ (Fin n)) :
    Matrix (((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) ⊕ (Fin m ⊕ Fin n))
      (((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) ⊕ (Fin m ⊕ Fin n)) ℝ :=
  let J := twoPlayerJacobian f g xbar ybar
  let D :=
    Matrix.fromBlocks (GameTheory.hessianXX f xbar ybar) 0 0 (GameTheory.hessianYY g xbar ybar)
  Matrix.fromBlocks (Matrix.fromBlocks 1 0 1 0)
    (Matrix.of fun r c ↦ match r with
      | Sum.inl r₁ => if r₁ = c then h / Real.sqrt ε else 0 | Sum.inr _ => 0)
    (Matrix.of fun r c ↦ match c with
      | Sum.inl c₁ => β₁ * (J + D) r c₁ | Sum.inr c₂ => -(β₁ * D r c₂))
    ((1 - β₁) • 1)

theorem acomLaggedAdamMomentumBlock_def {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (h β₁ ε : ℝ) (xbar : EuclideanSpace ℝ (Fin m)) (ybar : EuclideanSpace ℝ (Fin n)) :
    acomLaggedAdamMomentumBlock f g h β₁ ε xbar ybar =
      let J := twoPlayerJacobian f g xbar ybar
      let D :=
        Matrix.fromBlocks (GameTheory.hessianXX f xbar ybar) 0 0 (GameTheory.hessianYY g xbar ybar)
      Matrix.fromBlocks (Matrix.fromBlocks 1 0 1 0)
        (Matrix.of fun r c ↦ match r with
          | Sum.inl r₁ => if r₁ = c then h / Real.sqrt ε else 0 | Sum.inr _ => 0)
        (Matrix.of fun r c ↦ match c with
          | Sum.inl c₁ => β₁ * (J + D) r c₁ | Sum.inr c₂ => -(β₁ * D r c₂))
        ((1 - β₁) • 1) := by rfl

/-- Full stationary Jacobian of `acomLaggedAdamMap` at `(xbar, ybar, xbar, ybar, 0, 0, 0, 0)`. -/
noncomputable def acomLaggedAdamJacobian {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (h β₁ β₂ ε : ℝ) (xbar : EuclideanSpace ℝ (Fin m)) (ybar : EuclideanSpace ℝ (Fin n)) :
    Matrix ((((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) ⊕ (Fin m ⊕ Fin n)) ⊕ (Fin m ⊕ Fin n))
      ((((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) ⊕ (Fin m ⊕ Fin n)) ⊕ (Fin m ⊕ Fin n)) ℝ :=
  Matrix.fromBlocks (acomLaggedAdamMomentumBlock f g h β₁ ε xbar ybar) 0 0
    (Matrix.fromBlocks ((1 - β₂) • 1) 0 0 ((1 - β₂) • 1))

theorem acomLaggedAdamJacobian_def {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (h β₁ β₂ ε : ℝ) (xbar : EuclideanSpace ℝ (Fin m)) (ybar : EuclideanSpace ℝ (Fin n)) :
    acomLaggedAdamJacobian f g h β₁ β₂ ε xbar ybar =
      Matrix.fromBlocks (acomLaggedAdamMomentumBlock f g h β₁ ε xbar ybar) 0 0
        (Matrix.fromBlocks ((1 - β₂) • 1) 0 0 ((1 - β₂) • 1)) := by rfl

private lemma mulVec_acomLaggedAdamMomentumBlock {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (h β₁ ε : ℝ) (xbar : EuclideanSpace ℝ (Fin m)) (ybar : EuclideanSpace ℝ (Fin n))
    (x : Fin m → ℝ) (y : Fin n → ℝ) (px : Fin m → ℝ) (py : Fin n → ℝ)
    (mx : Fin m → ℝ) (my : Fin n → ℝ) :
    acomLaggedAdamMomentumBlock f g h β₁ ε xbar ybar *ᵥ
        Sum.elim (Sum.elim (Sum.elim x y) (Sum.elim px py)) (Sum.elim mx my) =
      Sum.elim
        (Sum.elim
          (Sum.elim (fun i ↦ x i + (h / Real.sqrt ε) * mx i)
            (fun j ↦ y j + (h / Real.sqrt ε) * my j))
          (Sum.elim x y))
        (Sum.elim
          (fun i ↦ (1 - β₁) * mx i + β₁ * (2 * (GameTheory.hessianXX f xbar ybar *ᵥ x) i +
            (GameTheory.hessianXY f xbar ybar *ᵥ y) i -
            (GameTheory.hessianXX f xbar ybar *ᵥ px) i))
          (fun j ↦ (1 - β₁) * my j + β₁ * ((hessianYX g xbar ybar *ᵥ x) j +
            2 * (GameTheory.hessianYY g xbar ybar *ᵥ y) j -
            (GameTheory.hessianYY g xbar ybar *ᵥ py) j))) := by
  rw [acomLaggedAdamMomentumBlock_def]
  dsimp only
  simp only [Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, add_zero]
  have pull : ∀ {ι : Type} [Fintype ι] (c : ℝ) (u v : ι → ℝ),
      ∑ a, c * u a * v a = c * ∑ a, u a * v a := fun c u v ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  ext idx
  rcases idx with ((i | j) | (i | j)) | (i | j)
  · simp [Matrix.mulVec, dotProduct]
  · simp [Matrix.mulVec, dotProduct]
  · simp [Matrix.mulVec, dotProduct]
  · simp [Matrix.mulVec, dotProduct]
  · simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type, twoPlayerJacobian_def,
      Matrix.add_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
      add_mul, mul_add, neg_mul, mul_zero, zero_mul, add_zero, Finset.sum_const_zero,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    linear_combination pull β₁ (GameTheory.hessianXX f xbar ybar i) x +
      pull β₁ (GameTheory.hessianXY f xbar ybar i) y +
      pull β₁ (GameTheory.hessianXX f xbar ybar i) x -
      pull β₁ (GameTheory.hessianXX f xbar ybar i) px
  · simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type, twoPlayerJacobian_def,
      Matrix.add_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      add_mul, mul_add, neg_mul, mul_zero, zero_mul, zero_add, Finset.sum_const_zero,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    linear_combination pull β₁ (hessianYX g xbar ybar j) x +
      pull β₁ (GameTheory.hessianYY g xbar ybar j) y +
      pull β₁ (GameTheory.hessianYY g xbar ybar j) y -
      pull β₁ (GameTheory.hessianYY g xbar ybar j) py

private lemma hasFDerivAt_laggedAdam_gradUpdateX {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin m)} {ybar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (xbar, ybar)) (i : Fin m) :
    ∃ dux : LaggedAdamIterate m n →L[ℝ] ℝ,
      HasFDerivAt (fun r : LaggedAdamIterate m n ↦
        acomGradUpdateX f r.1 r.2.1 (r.1 - r.2.2.1).ofLp i)
        dux (xbar, ybar, xbar, ybar, 0, 0, 0, 0) ∧
        ∀ w : LaggedAdamIterate m n, dux w =
          2 * (GameTheory.hessianXX f xbar ybar *ᵥ w.1.ofLp) i +
            (GameTheory.hessianXY f xbar ybar *ᵥ w.2.1.ofLp) i -
            (GameTheory.hessianXX f xbar ybar *ᵥ w.2.2.1.ofLp) i := by
  let pXY : LaggedAdamIterate m n →L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let pXYX : LaggedAdamIterate m n →L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
        ((ContinuousLinearMap.fst ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
  have hgrad := (hasFDerivAt_gradXVec hf i).comp (xbar, ybar, xbar, ybar, 0, 0, 0, 0)
    pXY.hasFDerivAt
  have hhess := (hasFDerivAt_hessianXX_sub_mulVec_at_diag hf i).comp
    (xbar, ybar, xbar, ybar, 0, 0, 0, 0) pXYX.hasFDerivAt
  refine ⟨_, (hgrad.add hhess).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
    simp only [Pi.add_apply, Function.comp_apply, pXY, pXYX, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      acomGradUpdateX_apply]),
    fun w ↦ ?_⟩
  rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have h1 := gradXVec_fderiv_apply hf i (w.1, w.2.1)
  simp only [pXY, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at h1 ⊢
  rw [h1]
  simp only [pXYX, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', EuclideanSpace.coe_proj,
    WithLp.ofLp_sub, Pi.sub_apply, Matrix.mulVec, dotProduct]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_comm (w.1.ofLp _), mul_comm (w.2.1.ofLp _)]
  ring

private lemma hasFDerivAt_laggedAdam_gradUpdateY {m n : ℕ}
    {g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin m)} {ybar : EuclideanSpace ℝ (Fin n)}
    (hg : ContDiffAt ℝ 2 g (xbar, ybar)) (j : Fin n) :
    ∃ duy : LaggedAdamIterate m n →L[ℝ] ℝ,
      HasFDerivAt (fun r : LaggedAdamIterate m n ↦
        acomGradUpdateY g r.1 r.2.1 (r.2.1 - r.2.2.2.1).ofLp j)
        duy (xbar, ybar, xbar, ybar, 0, 0, 0, 0) ∧
        ∀ w : LaggedAdamIterate m n, duy w =
          (hessianYX g xbar ybar *ᵥ w.1.ofLp) j +
            2 * (GameTheory.hessianYY g xbar ybar *ᵥ w.2.1.ofLp) j -
            (GameTheory.hessianYY g xbar ybar *ᵥ w.2.2.2.1.ofLp) j := by
  let pXY : LaggedAdamIterate m n →L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let pXYY : LaggedAdamIterate m n →L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
        ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))))
  have hgrad := (hasFDerivAt_gradYVec hg j).comp (xbar, ybar, xbar, ybar, 0, 0, 0, 0)
    pXY.hasFDerivAt
  have hhess := (hasFDerivAt_hessianYY_sub_mulVec_at_diag hg j).comp
    (xbar, ybar, xbar, ybar, 0, 0, 0, 0) pXYY.hasFDerivAt
  refine ⟨_, (hgrad.add hhess).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
    simp only [Pi.add_apply, Function.comp_apply, pXY, pXYY, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      acomGradUpdateY_apply]),
    fun w ↦ ?_⟩
  rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have h1 := gradYVec_fderiv_apply hg j (w.1, w.2.1)
  simp only [pXY, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at h1 ⊢
  rw [h1]
  simp only [pXYY, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', EuclideanSpace.coe_proj,
    WithLp.ofLp_sub, Pi.sub_apply, Matrix.mulVec, dotProduct]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_comm (w.1.ofLp _), mul_comm (w.2.1.ofLp _)]
  ring

/-- Exact `C^2` stationary Fréchet linearization of `acomLaggedAdamMap` at
`(xbar, ybar, xbar, ybar, 0, 0, 0, 0)`, proving the Jacobian equals `acomLaggedAdamJacobian`. -/
theorem hasFDerivAt_acomLaggedAdamMap_at_stationary {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin m)} {ybar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (xbar, ybar)) (hg : ContDiffAt ℝ 2 g (xbar, ybar))
    (hv0 : twoPlayerVectorField f g (xbar, ybar) = 0)
    (h β₁ β₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : LaggedAdamIterate m n →L[ℝ] LaggedAdamIterate m n,
      HasFDerivAt (acomLaggedAdamMap f g h β₁ β₂ ε) L (xbar, ybar, xbar, ybar, 0, 0, 0, 0) ∧
      (laggedAdamLinearEquiv m n).conj L.toLinearMap =
        Matrix.toLin' (acomLaggedAdamJacobian f g h β₁ β₂ ε xbar ybar) := by
  let q₀ : LaggedAdamIterate m n := (xbar, ybar, xbar, ybar, 0, 0, 0, 0)
  rcases (lagged_vec_eq_zero_iff f g xbar ybar).mp hv0 with ⟨hgx0, hgy0⟩
  let e := (laggedAdamLinearEquiv m n).toContinuousLinearEquiv
  let M := acomLaggedAdamJacobian f g h β₁ β₂ ε xbar ybar
  let Mclm := (Matrix.toLin' M).toContinuousLinearMap
  let L := e.symm.toContinuousLinearMap.comp (Mclm.comp e.toContinuousLinearMap)
  let cCoord := fun idx ↦ (ContinuousLinearMap.proj idx).comp e.toContinuousLinearMap
  have hsq_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hstep : ∀ (idxM idxV), cCoord idxM q₀ = 0 → cCoord idxV q₀ = 0 →
      HasFDerivAt (fun r : LaggedAdamIterate m n ↦
        h * cCoord idxM r / Real.sqrt (cCoord idxV r + ε))
        ((h / Real.sqrt ε) • cCoord idxM) q₀ := fun idxM idxV hm0 hv0' ↦
    ((((cCoord idxM).hasFDerivAt (x := q₀)).const_mul h |>.mul
      (((((cCoord idxV).differentiableAt.add_const ε).sqrt (by simp [hv0', hε.ne'])).inv
        (by simp [hv0', hsq_ne])).hasFDerivAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [hm0, hv0']; ring)
  have he : ∀ r, e r = laggedAdamLinearEquiv m n r := fun _ ↦ rfl
  have hc : ∀ idx r, cCoord idx r = laggedAdamLinearEquiv m n r idx := fun _ _ ↦ rfl
  have hmom : ∀ (β : ℝ) {u : LaggedAdamIterate m n → ℝ} {du : LaggedAdamIterate m n →L[ℝ] ℝ}
      (idxV), u q₀ = 0 → HasFDerivAt u du q₀ →
      HasFDerivAt (fun r ↦ (1 - β) * cCoord idxV r + β * (u r) ^ 2)
        ((1 - β) • cCoord idxV) q₀ :=
    fun β u du idxV u0 hdu ↦
      ((((cCoord idxV).hasFDerivAt.const_mul (1 - β)).add ((hdu.pow 2).const_mul β)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [u0]))
  have hcoord : ∀ idx {u : LaggedAdamIterate m n → ℝ} {u' : LaggedAdamIterate m n →L[ℝ] ℝ},
      HasFDerivAt u u' q₀ → (∀ r, e (acomLaggedAdamMap f g h β₁ β₂ ε r) idx = u r) →
      (∀ w, u' w = (M *ᵥ laggedAdamLinearEquiv m n w) idx) →
      HasFDerivAt (fun r ↦ e (acomLaggedAdamMap f g h β₁ β₂ ε r) idx)
        ((ContinuousLinearMap.proj idx).comp (Mclm.comp e.toContinuousLinearMap)) q₀ :=
    fun _ _ _ hu heq hlin ↦
      (hu.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)).congr_fderiv
        (ContinuousLinearMap.ext hlin)
  have hpi : HasFDerivAt (fun r ↦ e (acomLaggedAdamMap f g h β₁ β₂ ε r))
      (Mclm.comp e.toContinuousLinearMap) q₀ := by
    rw [show Mclm.comp e.toContinuousLinearMap = ContinuousLinearMap.pi fun idx ↦
        (ContinuousLinearMap.proj idx).comp (Mclm.comp e.toContinuousLinearMap) from
      ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ rfl]
    refine hasFDerivAt_pi.mpr fun idx ↦ ?_
    rcases idx with (((i | j) | (i | j)) | (i | j)) | (i | j)
    · refine hcoord _ ((cCoord (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))).hasFDerivAt.add
        (hstep (Sum.inl (Sum.inr (Sum.inl i))) (Sum.inr (Sum.inl i)) rfl rfl))
        (fun _ ↦ by simp [he, hc, laggedAdamLinearEquiv_apply]) fun w ↦ by
          simp only [add_apply, smul_apply, smul_eq_mul, hc, M, acomLaggedAdamJacobian_def,
            laggedAdamLinearEquiv_apply, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
            Sum.elim_comp_inl, mulVec_acomLaggedAdamMomentumBlock, Sum.elim_inl, Sum.elim_inr,
            add_zero]
    · refine hcoord _ ((cCoord (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))).hasFDerivAt.add
        (hstep (Sum.inl (Sum.inr (Sum.inr j))) (Sum.inr (Sum.inr j)) rfl rfl))
        (fun _ ↦ by simp [he, hc, laggedAdamLinearEquiv_apply]) fun w ↦ by
          simp only [add_apply, smul_apply, smul_eq_mul, hc, M, acomLaggedAdamJacobian_def,
            laggedAdamLinearEquiv_apply, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
            Sum.elim_comp_inl, mulVec_acomLaggedAdamMomentumBlock, Sum.elim_inl, Sum.elim_inr,
            add_zero]
    · refine hcoord _ (cCoord (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))).hasFDerivAt
        (fun _ ↦ by simp [he, hc, laggedAdamLinearEquiv_apply]) fun w ↦ by
          simp only [hc, M, acomLaggedAdamJacobian_def, laggedAdamLinearEquiv_apply,
            Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Sum.elim_comp_inl,
            mulVec_acomLaggedAdamMomentumBlock, Sum.elim_inl, Sum.elim_inr, add_zero]
    · refine hcoord _ (cCoord (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))).hasFDerivAt
        (fun _ ↦ by simp [he, hc, laggedAdamLinearEquiv_apply]) fun w ↦ by
          simp only [hc, M, acomLaggedAdamJacobian_def, laggedAdamLinearEquiv_apply,
            Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Sum.elim_comp_inl,
            mulVec_acomLaggedAdamMomentumBlock, Sum.elim_inl, Sum.elim_inr, add_zero]
    · rcases hasFDerivAt_laggedAdam_gradUpdateX hf i with ⟨dux, hdux, hdux_eval⟩
      refine hcoord _ (((cCoord (Sum.inl (Sum.inr (Sum.inl i)))).hasFDerivAt.const_mul
        (1 - β₁)).add (hdux.const_mul β₁))
        (fun _ ↦ by simp [he, hc, laggedAdamLinearEquiv_apply]) fun w ↦ by
          rw [add_apply, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul, hdux_eval w]
          simp only [hc, M, acomLaggedAdamJacobian_def, laggedAdamLinearEquiv_apply,
            Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Sum.elim_comp_inl,
            mulVec_acomLaggedAdamMomentumBlock, Sum.elim_inl, Sum.elim_inr, add_zero]
    · rcases hasFDerivAt_laggedAdam_gradUpdateY hg j with ⟨duy, hduy, hduy_eval⟩
      refine hcoord _ (((cCoord (Sum.inl (Sum.inr (Sum.inr j)))).hasFDerivAt.const_mul
        (1 - β₁)).add (hduy.const_mul β₁))
        (fun _ ↦ by simp [he, hc, laggedAdamLinearEquiv_apply]) fun w ↦ by
          rw [add_apply, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul, hduy_eval w]
          simp only [hc, M, acomLaggedAdamJacobian_def, laggedAdamLinearEquiv_apply,
            Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Sum.elim_comp_inl,
            mulVec_acomLaggedAdamMomentumBlock, Sum.elim_inl, Sum.elim_inr, add_zero]
    · rcases hasFDerivAt_laggedAdam_gradUpdateX hf i with ⟨dux, hdux, _⟩
      have hu0 : acomGradUpdateX f q₀.1 q₀.2.1 (q₀.1 - q₀.2.2.1).ofLp i = 0 := by
        dsimp only [q₀]; rw [sub_self, WithLp.ofLp_zero, acomGradUpdateX_zero, hgx0]; rfl
      refine hcoord _ (hmom β₂ (Sum.inr (Sum.inl i)) hu0 hdux)
        (fun _ ↦ by simp [he, hc, laggedAdamLinearEquiv_apply]) fun w ↦ by
          simp only [smul_apply, smul_eq_mul, hc, M, acomLaggedAdamJacobian_def,
            laggedAdamLinearEquiv_apply, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
            Matrix.smul_mulVec, Matrix.one_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
            Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, zero_add, add_zero]
    · rcases hasFDerivAt_laggedAdam_gradUpdateY hg j with ⟨duy, hduy, _⟩
      have hu0 : acomGradUpdateY g q₀.1 q₀.2.1 (q₀.2.1 - q₀.2.2.2.1).ofLp j = 0 := by
        dsimp only [q₀]; rw [sub_self, WithLp.ofLp_zero, acomGradUpdateY_zero, hgy0]; rfl
      refine hcoord _ (hmom β₂ (Sum.inr (Sum.inr j)) hu0 hduy)
        (fun _ ↦ by simp [he, hc, laggedAdamLinearEquiv_apply]) fun w ↦ by
          simp only [smul_apply, smul_eq_mul, hc, M, acomLaggedAdamJacobian_def,
            laggedAdamLinearEquiv_apply, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
            Matrix.smul_mulVec, Matrix.one_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
            Sum.elim_inr, Pi.smul_apply, zero_add]
  refine ⟨L, (e.symm.toContinuousLinearMap.hasFDerivAt.comp q₀ hpi).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ (e.symm_apply_apply _).symm), LinearMap.ext fun w ↦ ?_⟩
  rw [LinearEquiv.conj_apply]
  change laggedAdamLinearEquiv m n ((laggedAdamLinearEquiv m n).symm (Mclm
    (laggedAdamLinearEquiv m n ((laggedAdamLinearEquiv m n).symm w)))) = Matrix.toLin' M w
  simp only [LinearEquiv.apply_symm_apply]; rfl

/-- Repaired local R-linear convergence of state-lagged ACOM-ADAM: if `(xbar, ybar)` is a `C^2`
stationary point, `h ≠ 0`, `0 < β₁`, `0 < β₂ < 2`, `0 < ε`, and `H` is a quadratic positive
definite Lyapunov matrix strictly decreasing along `acomLaggedAdamMomentumBlock`, then
`acomLaggedAdamMap` converges locally R-linearly on an invariant open neighborhood
`U ⊆ laggedAdamDomain m n ε`. -/
theorem acomLaggedAdam_local_convergence_of_lyapunov {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin m)} {ybar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (xbar, ybar)) (hg : ContDiffAt ℝ 2 g (xbar, ybar))
    (hv0 : twoPlayerVectorField f g (xbar, ybar) = 0)
    {h β₁ β₂ ε : ℝ} (hh : h ≠ 0) (hβ₁ : 0 < β₁) (hβ₂_pos : 0 < β₂) (hβ₂_lt : β₂ < 2) (hε : 0 < ε)
    (H : Matrix (((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) ⊕ (Fin m ⊕ Fin n))
      (((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) ⊕ (Fin m ⊕ Fin n)) ℝ)
    (hH : GameTheory.IsQuadPosDef H)
    (hdec : ∀ u : (((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) ⊕ (Fin m ⊕ Fin n)) → ℝ, u ≠ 0 →
      (acomLaggedAdamMomentumBlock f g h β₁ ε xbar ybar *ᵥ u) ⬝ᵥ
        (H *ᵥ (acomLaggedAdamMomentumBlock f g h β₁ ε xbar ybar *ᵥ u)) < u ⬝ᵥ (H *ᵥ u)) :
    let F := acomLaggedAdamMap f g h β₁ β₂ ε
    let qbar : LaggedAdamIterate m n := (xbar, ybar, xbar, ybar, 0, 0, 0, 0)
    Dynamics.IsDiscreteAttractingPt F qbar ∧
      ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ U ⊆ laggedAdamDomain m n ε,
        IsOpen U ∧ qbar ∈ U ∧ Set.MapsTo F U U ∧
        (∀ p₀ ∈ U, (fun k ↦ F^[k] p₀ - qbar) =O[Filter.atTop] (fun k ↦ r ^ k)) ∧
        (∀ p₀ ∈ U, Filter.Tendsto (fun k ↦ F^[k] p₀) Filter.atTop (𝓝 qbar)) := by
  intro F qbar
  have hq_dom : qbar ∈ laggedAdamDomain m n ε := stationary_mem_laggedAdamDomain xbar ybar hε
  rcases hasFDerivAt_acomLaggedAdamMap_at_stationary hf hg hv0 h β₁ β₂ hε with ⟨L, hFL, hconj⟩
  have hmom := isDiscreteAttracting_of_quadratic_lyapunov
    (acomLaggedAdamMomentumBlock f g h β₁ ε xbar ybar) H hH hdec
  have hv_attr : Dynamics.IsDiscreteAttracting (Matrix.toLin' (Matrix.fromBlocks
      ((1 - β₂) • (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0
      ((1 - β₂) • (1 : Matrix (Fin n) (Fin n) ℝ)))) := by
    rw [Dynamics.isDiscreteAttracting_iff]
    intro μ hμ
    rw [mem_complexifiedSpectrum_fromBlocks_zero, mem_complexifiedSpectrum_smul_one_iff,
      mem_complexifiedSpectrum_smul_one_iff] at hμ
    rcases hμ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_lt] <;> constructor <;> linarith
  have hattr_J : Dynamics.IsDiscreteAttracting
      (Matrix.toLin' (acomLaggedAdamJacobian f g h β₁ β₂ ε xbar ybar)) :=
    (Dynamics.isDiscreteAttracting_toLin'_fromBlocks_zero₁₂_iff _ _ _).mpr ⟨hmom, hv_attr⟩
  have hattr_L : Dynamics.IsDiscreteAttracting L.toLinearMap := by
    rw [Dynamics.isDiscreteAttracting_iff,
      complexifiedSpectrum_conj_toLin' (laggedAdamLinearEquiv m n) L.toLinearMap _ hconj]
    exact hattr_J
  have hattr_pt : Dynamics.IsDiscreteAttractingPt F qbar :=
    ⟨(acomLaggedAdamMap_isFixedPt_iff f g hh hβ₁ hβ₂_pos hq_dom).mpr
      ⟨hv0, rfl, rfl, rfl, rfl, rfl, rfl⟩, hFL.differentiableAt, by rwa [hFL.fderiv]⟩
  rcases Dynamics.exists_isOpen_tendsto_iterate_of_isDiscreteAttractingPt
      (isOpen_laggedAdamDomain m n ε) hq_dom hattr_pt with
    ⟨r, hr, U, hU_sub, hU_open, hqU, hmaps, _, hO, htend⟩
  exact ⟨hattr_pt, r, hr, U, hU_sub, hU_open, hqU, hmaps, hO, htend⟩

/-- Coupled non-degenerate state-lagged ACOM-ADAM convergence witness on
`GameTheory.dampedBilinearPayoff` (`hessianXY = 1 ≠ 0`) with `(h, β₁, β₂, ε) = (1/8, 1/2, 1/2, 4)`.
-/
theorem acomLaggedAdam_dampedBilinear_witness :
    let f := GameTheory.dampedBilinearPayoff
    let F := acomLaggedAdamMap f (fun p ↦ -f p) (1 / 8) (1 / 2) (1 / 2) 4
    GameTheory.hessianXY f 0 0 ≠ 0 ∧ GameTheory.IsStrictLocalNashEq f 0 0 ∧
      Dynamics.IsDiscreteAttractingPt F (0, 0, 0, 0, 0, 0, 0, 0) ∧
      ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ U ⊆ laggedAdamDomain 1 1 4,
        IsOpen U ∧ ((0, 0, 0, 0, 0, 0, 0, 0) : LaggedAdamIterate 1 1) ∈ U ∧ Set.MapsTo F U U ∧
        (∀ p₀ ∈ U, (fun k ↦ F^[k] p₀ - (0, 0, 0, 0, 0, 0, 0, 0)) =O[Filter.atTop]
          (fun k ↦ r ^ k)) ∧
        (∀ p₀ ∈ U, Filter.Tendsto (fun k ↦ F^[k] p₀) Filter.atTop
          (𝓝 (0, 0, 0, 0, 0, 0, 0, 0))) := by
  intro f F
  rcases GameTheory.isStrictLocalNashEq_dampedBilinearPayoff with ⟨hnash, _, _⟩
  rcases dampedBilinear_zeroSum_derivs with ⟨hCinf, hv0, hxx, hyy, hxy, hyx⟩
  have hxy_ne : GameTheory.hessianXY f 0 0 ≠ 0 := fun h0 ↦
    one_ne_zero (by have h1 := congrFun (congrFun hxy 0) 0; rw [h0] at h1; exact h1.symm)
  have hC2 : ContDiffAt ℝ 2 f (0, 0) := (hCinf.of_le le_top).contDiffAt
  let H : Matrix (((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ⊕ (Fin 1 ⊕ Fin 1))
      (((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
    Matrix.fromBlocks (Matrix.fromBlocks (16 • 1) 0 0 1)
      (Matrix.of fun r c ↦ match r with | Sum.inl r₁ => if r₁ = c then 2 else 0 | Sum.inr _ => 0)
      (Matrix.of fun r c ↦ match c with | Sum.inl c₁ => if r = c₁ then 2 else 0 | Sum.inr _ => 0)
      1
  have hquad_eq : ∀ w : (((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ⊕ (Fin 1 ⊕ Fin 1)) → ℝ,
      w ⬝ᵥ (H *ᵥ w) =
        12 * (w (Sum.inl (Sum.inl (Sum.inl 0))) ^ 2 + w (Sum.inl (Sum.inl (Sum.inr 0))) ^ 2) +
          w (Sum.inl (Sum.inr (Sum.inl 0))) ^ 2 + w (Sum.inl (Sum.inr (Sum.inr 0))) ^ 2 +
          (2 * w (Sum.inl (Sum.inl (Sum.inl 0))) + w (Sum.inr (Sum.inl 0))) ^ 2 +
          (2 * w (Sum.inl (Sum.inl (Sum.inr 0))) + w (Sum.inr (Sum.inr 0))) ^ 2 := fun w ↦ by
    simp only [H, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.zero_mulVec, add_zero, zero_add]
    simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Pi.add_apply, Pi.smul_apply,
      Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, Matrix.of_apply, Function.comp_apply,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_true, ite_false]
    ring
  have hH : GameTheory.IsQuadPosDef H := (GameTheory.isQuadPosDef_iff H).mpr fun u hu ↦ by
    rw [hquad_eq u]
    set x := u (Sum.inl (Sum.inl (Sum.inl 0)))
    set y := u (Sum.inl (Sum.inl (Sum.inr 0)))
    set px := u (Sum.inl (Sum.inr (Sum.inl 0)))
    set py := u (Sum.inl (Sum.inr (Sum.inr 0)))
    set mx := u (Sum.inr (Sum.inl 0))
    set my := u (Sum.inr (Sum.inr 0))
    by_contra hle; push Not at hle
    have hx0 : x = 0 := by
      nlinarith [sq_nonneg y, sq_nonneg px, sq_nonneg py, sq_nonneg (2 * x + mx),
        sq_nonneg (2 * y + my)]
    have hy0 : y = 0 := by
      nlinarith [sq_nonneg x, sq_nonneg px, sq_nonneg py, sq_nonneg (2 * x + mx),
        sq_nonneg (2 * y + my)]
    have hpx0 : px = 0 := by
      nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg py, sq_nonneg (2 * x + mx),
        sq_nonneg (2 * y + my)]
    have hpy0 : py = 0 := by
      nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg px, sq_nonneg (2 * x + mx),
        sq_nonneg (2 * y + my)]
    have hmx0 : mx = 0 := by
      have : (2 * x + mx) ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg px, sq_nonneg py, sq_nonneg (2 * y + my)]
      rw [hx0, mul_zero, zero_add] at this; exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
    have hmy0 : my = 0 := by
      have : (2 * y + my) ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg px, sq_nonneg py, sq_nonneg (2 * x + mx)]
      rw [hy0, mul_zero, zero_add] at this; exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
    exact hu (funext fun r ↦ by
      rcases r with ((i | j) | (i | j)) | (i | j) <;> simp only [Fin.eq_zero]
      · exact hx0
      · exact hy0
      · exact hpx0
      · exact hpy0
      · exact hmx0
      · exact hmy0)
  have hdec : ∀ u : (((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ⊕ (Fin 1 ⊕ Fin 1)) → ℝ, u ≠ 0 →
      (acomLaggedAdamMomentumBlock f (fun p ↦ -f p) (1 / 8) (1 / 2) 4 0 0 *ᵥ u) ⬝ᵥ
        (H *ᵥ (acomLaggedAdamMomentumBlock f (fun p ↦ -f p) (1 / 8) (1 / 2) 4 0 0 *ᵥ u)) <
        u ⬝ᵥ (H *ᵥ u) := fun u hu ↦ by
    set x := u (Sum.inl (Sum.inl (Sum.inl 0)))
    set y := u (Sum.inl (Sum.inl (Sum.inr 0)))
    set px := u (Sum.inl (Sum.inr (Sum.inl 0)))
    set py := u (Sum.inl (Sum.inr (Sum.inr 0)))
    set mx := u (Sum.inr (Sum.inl 0))
    set my := u (Sum.inr (Sum.inr 0))
    have hxy_neg : GameTheory.hessianXY (fun p ↦ -f p) 0 0 = -1 := by
      rw [hessianXY_neg hC2, hxy]
    have hyx_neg : hessianYX (fun p ↦ -f p) 0 0 = -1 := by
      rw [hessianYX_neg hC2, hyx]
    have hyy_neg : GameTheory.hessianYY (fun p ↦ -f p) 0 0 = -1 := by
      rw [hessianYY_neg hC2, hyy]
    have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hdiff : u ⬝ᵥ (H *ᵥ u) -
        (acomLaggedAdamMomentumBlock f (fun p ↦ -f p) (1 / 8) (1 / 2) 4 0 0 *ᵥ u) ⬝ᵥ
          (H *ᵥ (acomLaggedAdamMomentumBlock f (fun p ↦ -f p) (1 / 8) (1 / 2) 4 0 0 *ᵥ u)) =
        (9 * mx - 5 * px + 10 * x - 5 * y) ^ 2 / 144 +
          (9 * my - 5 * py + 5 * x + 10 * y) ^ 2 / 144 +
          (-83 * px + 22 * x + 61 * y) ^ 2 / 11952 +
          (83 * py + 61 * x - 22 * y) ^ 2 / 11952 +
          (44 / 83 : ℝ) * (x ^ 2 + y ^ 2) := by
      dsimp only [f] at hxx hxy hyx_neg hyy_neg ⊢
      rw [hquad_eq u, hquad_eq _]
      simp only [acomLaggedAdamMomentumBlock_def, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.zero_mulVec]
      simp only [twoPlayerJacobian_def, hxx, hxy, hyx_neg, hyy_neg, hsqrt4, Function.comp_apply,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.add_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply,
        Matrix.one_apply_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_true, ite_false,
        x, y, px, py, mx, my]
      ring
    have hpos : 0 < u ⬝ᵥ (H *ᵥ u) -
        (acomLaggedAdamMomentumBlock f (fun p ↦ -f p) (1 / 8) (1 / 2) 4 0 0 *ᵥ u) ⬝ᵥ
          (H *ᵥ (acomLaggedAdamMomentumBlock f (fun p ↦ -f p) (1 / 8) (1 / 2) 4 0 0 *ᵥ u)) := by
      rw [hdiff]
      set q1 := (9 * mx - 5 * px + 10 * x - 5 * y) ^ 2 / 144
      set q2 := (9 * my - 5 * py + 5 * x + 10 * y) ^ 2 / 144
      set q3 := (-83 * px + 22 * x + 61 * y) ^ 2 / 11952
      set q4 := (83 * py + 61 * x - 22 * y) ^ 2 / 11952
      have hq1 : 0 ≤ q1 := by positivity
      have hq2 : 0 ≤ q2 := by positivity
      have hq3 : 0 ≤ q3 := by positivity
      have hq4 : 0 ≤ q4 := by positivity
      have hxy_nn : 0 ≤ (44 / 83 : ℝ) * (x ^ 2 + y ^ 2) := by positivity
      by_cases hx : x = 0 <;> by_cases hy : y = 0
      · by_cases hpx : px = 0 <;> by_cases hpy : py = 0
        · have hmx_my : mx ≠ 0 ∨ my ≠ 0 := by
            by_contra h0; push Not at h0
            exact hu (funext fun r ↦ by
              rcases r with ((i | j) | (i | j)) | (i | j) <;> simp only [Fin.eq_zero]
              · exact hx
              · exact hy
              · exact hpx
              · exact hpy
              · exact h0.1
              · exact h0.2)
          rcases hmx_my with hmx | hmy
          · have : 0 < q1 := by
              dsimp only [q1]; rw [hx, hy, hpx]
              exact div_pos (sq_pos_of_ne_zero fun h0 ↦ hmx (by linarith)) (by norm_num)
            linarith
          · have : 0 < q2 := by
              dsimp only [q2]; rw [hx, hy, hpy]
              exact div_pos (sq_pos_of_ne_zero fun h0 ↦ hmy (by linarith)) (by norm_num)
            linarith
        · have : 0 < q4 := by
            dsimp only [q4]; rw [hx, hy]
            exact div_pos (sq_pos_of_ne_zero fun h0 ↦ hpy (by linarith)) (by norm_num)
          linarith
        · have : 0 < q3 := by
            dsimp only [q3]; rw [hx, hy]
            exact div_pos (sq_pos_of_ne_zero fun h0 ↦ hpx (by linarith)) (by norm_num)
          linarith
        · have : 0 < q3 := by
            dsimp only [q3]; rw [hx, hy]
            exact div_pos (sq_pos_of_ne_zero fun h0 ↦ hpx (by linarith)) (by norm_num)
          linarith
      · have : 0 < (44 / 83 : ℝ) * (x ^ 2 + y ^ 2) := by positivity [sq_pos_of_ne_zero hy]
        linarith
      · have : 0 < (44 / 83 : ℝ) * (x ^ 2 + y ^ 2) := by positivity [sq_pos_of_ne_zero hx]
        linarith
      · have : 0 < (44 / 83 : ℝ) * (x ^ 2 + y ^ 2) := by positivity [sq_pos_of_ne_zero hx]
        linarith
    linarith
  have hconv := acomLaggedAdam_local_convergence_of_lyapunov (β₂ := 1 / 2) hC2 hC2.neg hv0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) H hH hdec
  exact ⟨hxy_ne, hnash, hconv⟩

end Papers.arxiv_2304_10317
