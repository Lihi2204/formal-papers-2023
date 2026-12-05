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
public import Papers.arxiv_2304_10317.TaylorAndSpectrum
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Section 3.1.2 Analysis: Convergence and Spectral Linearization of ACOM with ADAM

Formalizes Section 3.1.2 (`paper_arxiv.tex:244-369`, `\eqref{eqn:matrixA}`) of S. K. Danisetty,
S. R. Mylaram, and P. Kumar (*Adaptive Consensus Optimization Method for GANs*,
`arXiv:2304.10317v1`) under standard Lean axioms. For the full state-lagged iteration retaining
`(x_{t-1}, y_{t-1})` (`Δx = x - xPrev`, `Δy = y - yPrev`), see
`Papers/arxiv_2304_10317/LaggedAcom.lean` and `Papers/arxiv_2304_10317/LaggedAdam.lean`.

## Main declarations

- `AdamIterate`, `adamDomain`, `isOpen_adamDomain`, `zero_mem_adamDomain`, `acomAdamMap`,
  `acomAdamMap_isFixedPt_iff`, `acomAdamBlockP2`, `acomAdamBlockP3`, `acomAdamBlockQ1`,
  `acomAdamBlockQ1_zero`, `acomAdamBlockQ2`, `acomAdamBlockR1`,
  `acomAdamBlockR1_eq_zero_at_stationary`, `acomAdamBlockR3`, `acomAdamMomentumBlock`,
  `acomAdamLimitingA`, `one_add_smul_acomAdamLimitingA_eq_blocks`, `adamLinearEquiv`,
  `hasFDerivAt_acomAdamMap`, `hasFDerivAt_acomAdamMap_at_stationary`.
- `mem_complexifiedSpectrum_acomAdamLimitingA`,
  `mem_complexifiedSpectrum_acomAdamMomentumBlock_iff`, `strongBilinearPayoff`,
  `contDiff_strongBilinearPayoff`, `acomAdamLimitingA_not_hurwitz_of_strong_coupling`,
  `acomAdamMap_frozenZero_local_linear_convergence`,
  `acomAdamMap_frozenZero_dampedBilinear_witness`.

## Source correspondence

- `paper_arxiv.tex:245-257, 349`: `AdamIterate`, `adamDomain`, `acomAdamMap`,
  `acomAdamMap_isFixedPt_iff`.
- `paper_arxiv.tex:258-368` (`\eqref{eqn:matrixA}`): `acomAdamBlockP2..R3`,
  `acomAdamMomentumBlock`, `acomAdamLimitingA`, `hasFDerivAt_acomAdamMap`,
  `hasFDerivAt_acomAdamMap_at_stationary`.
- `paper_arxiv.tex:369`: `mem_complexifiedSpectrum_acomAdamLimitingA`,
  `mem_complexifiedSpectrum_acomAdamMomentumBlock_iff`, `strongBilinearPayoff`,
  `acomAdamLimitingA_not_hurwitz_of_strong_coupling`,
  `acomAdamMap_frozenZero_local_linear_convergence`,
  `acomAdamMap_frozenZero_dampedBilinear_witness`.

## Formalization Notes

- `paper_arxiv.tex:290, 324, 364`: `(2, 1)` Jacobian blocks write `D_{xy}^2 g` (and
  `D_{xyy} g Δy`) where exact differentiation requires `D_{yx}^2 g = (D_{xy}^2 g)ᵀ` (and
  `D_{yyx} g Δy`); witnessed by `hessianYX_ne_hessianXY_counterexample` in `TaylorAndSpectrum.lean`.
-/

public section
namespace Papers.arxiv_2304_10317
open Matrix
open scoped Topology Gradient ContDiff

/-! ### Part 1: ACOM-ADAM Fixed-Increment Map, Domain, and Fixed Points -/

/-- Six-component state `(x, y, m_x, m_y, v_x, v_y)` of the fixed-increment ACOM-ADAM iteration.
-/
abbrev AdamIterate (m n : ℕ) := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ×
  (Fin m → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)

/-- Positivity domain `{ q | (∀ i, 0 < v_x i + ε) ∧ (∀ j, 0 < v_y j + ε) }`. -/
def adamDomain (m n : ℕ) (ε : ℝ) : Set (AdamIterate m n) :=
  { q | (∀ i : Fin m, 0 < q.2.2.2.2.1 i + ε) ∧ (∀ j : Fin n, 0 < q.2.2.2.2.2 j + ε) }

theorem adamDomain_def (m n : ℕ) (ε : ℝ) : adamDomain m n ε =
    { q | (∀ i : Fin m, 0 < q.2.2.2.2.1 i + ε) ∧ (∀ j : Fin n, 0 < q.2.2.2.2.2 j + ε) } := by rfl

@[simp] theorem mem_adamDomain_iff {m n : ℕ} {ε : ℝ} {q : AdamIterate m n} :
    q ∈ adamDomain m n ε ↔
      (∀ i : Fin m, 0 < q.2.2.2.2.1 i + ε) ∧ (∀ j : Fin n, 0 < q.2.2.2.2.2 j + ε) := by rfl

/-- The positivity domain `adamDomain m n ε` is open in `AdamIterate m n`. -/
theorem isOpen_adamDomain (m n : ℕ) (ε : ℝ) : IsOpen (adamDomain m n ε) := by
  rw [show adamDomain m n ε = (⋂ i : Fin m, { q : AdamIterate m n | 0 < q.2.2.2.2.1 i + ε }) ∩
      (⋂ j : Fin n, { q : AdamIterate m n | 0 < q.2.2.2.2.2 j + ε }) by ext; simp]
  exact (isOpen_iInter_of_finite fun _ ↦ isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_iInter_of_finite fun _ ↦ isOpen_lt continuous_const (by fun_prop))

private lemma stationary_mem_adamDomain {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    (x, y, 0, 0, 0, 0) ∈ adamDomain m n ε := ⟨fun _ ↦ by simpa using hε, fun _ ↦ by simpa using hε⟩

/-- For `0 < ε`, the origin `0 : AdamIterate m n` lies in `adamDomain m n ε`. -/
theorem zero_mem_adamDomain {m n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (0 : AdamIterate m n) ∈ adamDomain m n ε := stationary_mem_adamDomain 0 0 hε

/-- Fixed-increment ACOM-ADAM update map `F(x, y, m_x, m_y, v_x, v_y)` parameterized by static
increments `(Δx, Δy)`. -/
noncomputable def acomAdamMap {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (h β₁ β₂ ε : ℝ) (Δx : Fin m → ℝ) (Δy : Fin n → ℝ) (q : AdamIterate m n) : AdamIterate m n :=
  (q.1 + WithLp.toLp 2 (fun i ↦ h * q.2.2.1 i / Real.sqrt (q.2.2.2.2.1 i + ε)),
   q.2.1 + WithLp.toLp 2 (fun j ↦ h * q.2.2.2.1 j / Real.sqrt (q.2.2.2.2.2 j + ε)),
   fun i ↦ (1 - β₁) * q.2.2.1 i + β₁ * acomGradUpdateX f q.1 q.2.1 Δx i,
   fun j ↦ (1 - β₁) * q.2.2.2.1 j + β₁ * acomGradUpdateY g q.1 q.2.1 Δy j,
   fun i ↦ (1 - β₂) * q.2.2.2.2.1 i + β₂ * (acomGradUpdateX f q.1 q.2.1 Δx i) ^ 2,
   fun j ↦ (1 - β₂) * q.2.2.2.2.2 j + β₂ * (acomGradUpdateY g q.1 q.2.1 Δy j) ^ 2)

section AcomAdamMapSimp
variable {m n : ℕ} (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
  (h β₁ β₂ ε : ℝ) (Δx : Fin m → ℝ) (Δy : Fin n → ℝ) (q : AdamIterate m n)
theorem acomAdamMap_def : acomAdamMap f g h β₁ β₂ ε Δx Δy q =
    (q.1 + WithLp.toLp 2 (fun i ↦ h * q.2.2.1 i / Real.sqrt (q.2.2.2.2.1 i + ε)),
     q.2.1 + WithLp.toLp 2 (fun j ↦ h * q.2.2.2.1 j / Real.sqrt (q.2.2.2.2.2 j + ε)),
     fun i ↦ (1 - β₁) * q.2.2.1 i + β₁ * acomGradUpdateX f q.1 q.2.1 Δx i,
     fun j ↦ (1 - β₁) * q.2.2.2.1 j + β₁ * acomGradUpdateY g q.1 q.2.1 Δy j,
     fun i ↦ (1 - β₂) * q.2.2.2.2.1 i + β₂ * (acomGradUpdateX f q.1 q.2.1 Δx i) ^ 2,
     fun j ↦ (1 - β₂) * q.2.2.2.2.2 j + β₂ * (acomGradUpdateY g q.1 q.2.1 Δy j) ^ 2) := by rfl
@[simp] theorem acomAdamMap_x : (acomAdamMap f g h β₁ β₂ ε Δx Δy q).1 =
    q.1 + WithLp.toLp 2 (fun i ↦ h * q.2.2.1 i / Real.sqrt (q.2.2.2.2.1 i + ε)) := by rfl
@[simp] theorem acomAdamMap_y : (acomAdamMap f g h β₁ β₂ ε Δx Δy q).2.1 =
    q.2.1 + WithLp.toLp 2 (fun j ↦ h * q.2.2.2.1 j / Real.sqrt (q.2.2.2.2.2 j + ε)) := by rfl
@[simp] theorem acomAdamMap_mx_apply (i : Fin m) : (acomAdamMap f g h β₁ β₂ ε Δx Δy q).2.2.1 i =
    (1 - β₁) * q.2.2.1 i + β₁ * acomGradUpdateX f q.1 q.2.1 Δx i := by rfl
@[simp] theorem acomAdamMap_my_apply (j : Fin n) : (acomAdamMap f g h β₁ β₂ ε Δx Δy q).2.2.2.1 j =
    (1 - β₁) * q.2.2.2.1 j + β₁ * acomGradUpdateY g q.1 q.2.1 Δy j := by rfl
@[simp] theorem acomAdamMap_vx_apply (i : Fin m) : (acomAdamMap f g h β₁ β₂ ε Δx Δy q).2.2.2.2.1 i =
    (1 - β₂) * q.2.2.2.2.1 i + β₂ * (acomGradUpdateX f q.1 q.2.1 Δx i) ^ 2 := by rfl
@[simp] theorem acomAdamMap_vy_apply (j : Fin n) : (acomAdamMap f g h β₁ β₂ ε Δx Δy q).2.2.2.2.2 j =
    (1 - β₂) * q.2.2.2.2.2 j + β₂ * (acomGradUpdateY g q.1 q.2.1 Δy j) ^ 2 := by rfl
end AcomAdamMapSimp

private lemma twoPlayerVectorField_eq_zero_iff {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    twoPlayerVectorField f g (x, y) = 0 ↔ gradXVec f x y = 0 ∧ gradYVec g x y = 0 := by
  rw [Prod.ext_iff, twoPlayerVectorField_fst, twoPlayerVectorField_snd, gradXVec_def, gradYVec_def]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨by simp [hx], by simp [hy]⟩,
    fun ⟨hx, hy⟩ ↦ ⟨WithLp.ofLp_injective 2 hx, WithLp.ofLp_injective 2 hy⟩⟩

private lemma acomAdamMap_isFixedPt_stationary {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hv0 : twoPlayerVectorField f g (x, y) = 0) (h β₁ β₂ ε : ℝ) :
    Function.IsFixedPt (acomAdamMap f g h β₁ β₂ ε 0 0) (x, y, 0, 0, 0, 0) := by
  rcases (twoPlayerVectorField_eq_zero_iff f g x y).mp hv0 with ⟨hgx0, hgy0⟩
  rw [Function.IsFixedPt, acomAdamMap_def]; dsimp only
  rw [acomGradUpdateX_zero, acomGradUpdateY_zero, hgx0, hgy0]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;> ext <;> simp

/-- Fixed-point characterization of the frozen-increment map `acomAdamMap f g h β₁ β₂ ε 0 0`: on
`adamDomain m n ε` with `h ≠ 0`, `0 < β₁`, and `0 < β₂`, fixed points satisfy `V(x, y) = 0` and
zero first and second moments. -/
theorem acomAdamMap_isFixedPt_iff {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ) {h β₁ β₂ ε : ℝ}
    (hh : h ≠ 0) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) {q : AdamIterate m n} (hq : q ∈ adamDomain m n ε) :
    Function.IsFixedPt (acomAdamMap f g h β₁ β₂ ε 0 0) q ↔
      twoPlayerVectorField f g (q.1, q.2.1) = 0 ∧
        q.2.2.1 = 0 ∧ q.2.2.2.1 = 0 ∧ q.2.2.2.2.1 = 0 ∧ q.2.2.2.2.2 = 0 := by
  rw [mem_adamDomain_iff] at hq
  refine ⟨fun hfix ↦ ?_, fun ⟨hv0, hmx0, hmy0, hvx0, hvy0⟩ ↦ ?_⟩
  · rw [Function.IsFixedPt] at hfix
    have hmul0 {a b : ℝ} (ha : a ≠ 0) (h : a * b = 0) : b = 0 := (mul_eq_zero.mp h).resolve_left ha
    have hmx0 : q.2.2.1 = 0 := funext fun i ↦ hmul0 hh <| (div_eq_zero_iff.mp <|
      add_eq_left.mp <| congrArg (fun p : AdamIterate m n ↦ p.1.ofLp i) hfix).resolve_right
        (Real.sqrt_pos.mpr (hq.1 i)).ne'
    have hmy0 : q.2.2.2.1 = 0 := funext fun j ↦ hmul0 hh <| (div_eq_zero_iff.mp <|
      add_eq_left.mp <| congrArg (fun p : AdamIterate m n ↦ p.2.1.ofLp j) hfix).resolve_right
        (Real.sqrt_pos.mpr (hq.2 j)).ne'
    have hgx0 : gradXVec f q.1 q.2.1 = 0 := funext fun i ↦ hmul0 hβ₁.ne' <| by
      have hi := congrArg (fun p : AdamIterate m n ↦ p.2.2.1 i) hfix
      simp only [acomAdamMap_mx_apply, acomGradUpdateX_zero, hmx0, Pi.zero_apply] at hi; linarith
    have hgy0 : gradYVec g q.1 q.2.1 = 0 := funext fun j ↦ hmul0 hβ₁.ne' <| by
      have hj := congrArg (fun p : AdamIterate m n ↦ p.2.2.2.1 j) hfix
      simp only [acomAdamMap_my_apply, acomGradUpdateY_zero, hmy0, Pi.zero_apply] at hj; linarith
    have hvx0 : q.2.2.2.2.1 = 0 := funext fun i ↦ hmul0 hβ₂.ne' <| by
      have hi := congrArg (fun p : AdamIterate m n ↦ p.2.2.2.2.1 i) hfix
      simp only [acomAdamMap_vx_apply, acomGradUpdateX_zero, hgx0, Pi.zero_apply] at hi; linarith
    have hvy0 : q.2.2.2.2.2 = 0 := funext fun j ↦ hmul0 hβ₂.ne' <| by
      have hj := congrArg (fun p : AdamIterate m n ↦ p.2.2.2.2.2 j) hfix
      simp only [acomAdamMap_vy_apply, acomGradUpdateY_zero, hgy0, Pi.zero_apply] at hj; linarith
    exact ⟨(twoPlayerVectorField_eq_zero_iff f g q.1 q.2.1).mpr ⟨hgx0, hgy0⟩,
      hmx0, hmy0, hvx0, hvy0⟩
  · rcases q with ⟨x, y, mx, my, vx, vy⟩; dsimp only at hv0 hmx0 hmy0 hvx0 hvy0
    subst hmx0 hmy0 hvx0 hvy0; exact acomAdamMap_isFixedPt_stationary hv0 h β₁ β₂ ε

/-! ### Part 2: Jacobian Blocks `P₁..R₃`, Limiting Matrix `A`, Full `C^3` & Stationary Derivatives
-/

/-- Jacobian block `P₂ = diag(h / √(v_x + ε), h / √(v_y + ε))` of `acomAdamMap`. -/
noncomputable def acomAdamBlockP2 (m n : ℕ) (h ε : ℝ) (vx : Fin m → ℝ) (vy : Fin n → ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Matrix.fromBlocks
  (Matrix.diagonal fun i ↦ h / Real.sqrt (vx i + ε)) 0
  0 (Matrix.diagonal fun j ↦ h / Real.sqrt (vy j + ε))

theorem acomAdamBlockP2_def (m n : ℕ) (h ε : ℝ) (vx : Fin m → ℝ) (vy : Fin n → ℝ) :
    acomAdamBlockP2 m n h ε vx vy = Matrix.fromBlocks
      (Matrix.diagonal fun i ↦ h / Real.sqrt (vx i + ε)) 0
      0 (Matrix.diagonal fun j ↦ h / Real.sqrt (vy j + ε)) := by rfl

/-- Jacobian block `P₃ = diag(-h m_x / (2 (v_x + ε)^{3/2}), -h m_y / (2 (v_y + ε)^{3/2}))` of
`acomAdamMap`. -/
noncomputable def acomAdamBlockP3 (m n : ℕ) (h ε : ℝ)
    (mx : Fin m → ℝ) (my : Fin n → ℝ) (vx : Fin m → ℝ) (vy : Fin n → ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Matrix.fromBlocks
  (Matrix.diagonal fun i ↦ -h * mx i / (2 * (vx i + ε) ^ ((3 : ℝ) / 2))) 0
  0 (Matrix.diagonal fun j ↦ -h * my j / (2 * (vy j + ε) ^ ((3 : ℝ) / 2)))

theorem acomAdamBlockP3_def (m n : ℕ) (h ε : ℝ)
    (mx : Fin m → ℝ) (my : Fin n → ℝ) (vx : Fin m → ℝ) (vy : Fin n → ℝ) :
    acomAdamBlockP3 m n h ε mx my vx vy = Matrix.fromBlocks
      (Matrix.diagonal fun i ↦ -h * mx i / (2 * (vx i + ε) ^ ((3 : ℝ) / 2))) 0
      0 (Matrix.diagonal fun j ↦ -h * my j / (2 * (vy j + ε) ^ ((3 : ℝ) / 2))) := by rfl

@[simp] theorem acomAdamBlockP3_zero (m n : ℕ) (h ε : ℝ) (vx : Fin m → ℝ) (vy : Fin n → ℝ) :
    acomAdamBlockP3 m n h ε 0 0 vx vy = 0 := by
  rw [acomAdamBlockP3_def]; ext (_ | _) (_ | _) <;> simp [Matrix.diagonal]

/-- Jacobian block `Q₂ = (1 - β₁) I` of `acomAdamMap`. -/
def acomAdamBlockQ2 (m n : ℕ) (β₁ : ℝ) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := (1 - β₁) • 1

theorem acomAdamBlockQ2_def (m n : ℕ) (β₁ : ℝ) : acomAdamBlockQ2 m n β₁ = (1 - β₁) • 1 := by rfl

/-- Jacobian block `R₃ = (1 - β₂) I` of `acomAdamMap`. -/
def acomAdamBlockR3 (m n : ℕ) (β₂ : ℝ) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := (1 - β₂) • 1

theorem acomAdamBlockR3_def (m n : ℕ) (β₂ : ℝ) : acomAdamBlockR3 m n β₂ = (1 - β₂) • 1 := by rfl

section MatrixBlocks
variable {m n : ℕ} (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)

/-- Jacobian block `Q₁` of `acomAdamMap`, incorporating the full second-order Hessian and
third-order derivative contractions with `(Δx, Δy)`. -/
noncomputable def acomAdamBlockQ1 (β₁ : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) (Δx : Fin m → ℝ) (Δy : Fin n → ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  β₁ • Matrix.fromBlocks
    (Matrix.of fun i k ↦ GameTheory.hessianXX f x y i k +
      fderiv ℝ (fun x' ↦ (GameTheory.hessianXX f x' y *ᵥ Δx) i) x
        (EuclideanSpace.single k 1))
    (Matrix.of fun i l ↦ GameTheory.hessianXY f x y i l +
      fderiv ℝ (fun y' ↦ (GameTheory.hessianXX f x y' *ᵥ Δx) i) y
        (EuclideanSpace.single l 1))
    (Matrix.of fun j k ↦ hessianYX g x y j k +
      fderiv ℝ (fun x' ↦ (GameTheory.hessianYY g x' y *ᵥ Δy) j) x
        (EuclideanSpace.single k 1))
    (Matrix.of fun j l ↦ GameTheory.hessianYY g x y j l +
      fderiv ℝ (fun y' ↦ (GameTheory.hessianYY g x y' *ᵥ Δy) j) y
        (EuclideanSpace.single l 1))

theorem acomAdamBlockQ1_def (β₁ : ℝ) (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (Δx : Fin m → ℝ) (Δy : Fin n → ℝ) :
    acomAdamBlockQ1 f g β₁ x y Δx Δy = β₁ • Matrix.fromBlocks
      (Matrix.of fun i k ↦ GameTheory.hessianXX f x y i k +
        fderiv ℝ (fun x' ↦ (GameTheory.hessianXX f x' y *ᵥ Δx) i) x
          (EuclideanSpace.single k 1))
      (Matrix.of fun i l ↦ GameTheory.hessianXY f x y i l +
        fderiv ℝ (fun y' ↦ (GameTheory.hessianXX f x y' *ᵥ Δx) i) y
          (EuclideanSpace.single l 1))
      (Matrix.of fun j k ↦ hessianYX g x y j k +
        fderiv ℝ (fun x' ↦ (GameTheory.hessianYY g x' y *ᵥ Δy) j) x
          (EuclideanSpace.single k 1))
      (Matrix.of fun j l ↦ GameTheory.hessianYY g x y j l +
        fderiv ℝ (fun y' ↦ (GameTheory.hessianYY g x y' *ᵥ Δy) j) y
          (EuclideanSpace.single l 1)) := by rfl

/-- At `Δx = 0, Δy = 0`, `acomAdamBlockQ1` simplifies to `β₁ • twoPlayerJacobian f g x y`. -/
@[simp] theorem acomAdamBlockQ1_zero (β₁ : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    acomAdamBlockQ1 f g β₁ x y 0 0 = β₁ • twoPlayerJacobian f g x y := by
  rw [acomAdamBlockQ1_def, twoPlayerJacobian_def]
  congr 1
  ext (_ | _) (_ | _) <;> simp

/-- Jacobian block `R₁` of `acomAdamMap`, capturing the second-moment derivatives with respect to
`(x, y)` for arbitrary increments `(Δx, Δy)`. -/
noncomputable def acomAdamBlockR1 (β₂ : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) (Δx : Fin m → ℝ) (Δy : Fin n → ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun i k ↦ 2 * β₂ * acomGradUpdateX f x y Δx i *
      (GameTheory.hessianXX f x y i k +
        fderiv ℝ (fun x' ↦ (GameTheory.hessianXX f x' y *ᵥ Δx) i) x
          (EuclideanSpace.single k 1)))
    (Matrix.of fun i l ↦ 2 * β₂ * acomGradUpdateX f x y Δx i *
      (GameTheory.hessianXY f x y i l +
        fderiv ℝ (fun y' ↦ (GameTheory.hessianXX f x y' *ᵥ Δx) i) y
          (EuclideanSpace.single l 1)))
    (Matrix.of fun j k ↦ 2 * β₂ * acomGradUpdateY g x y Δy j *
      (hessianYX g x y j k +
        fderiv ℝ (fun x' ↦ (GameTheory.hessianYY g x' y *ᵥ Δy) j) x
          (EuclideanSpace.single k 1)))
    (Matrix.of fun j l ↦ 2 * β₂ * acomGradUpdateY g x y Δy j *
      (GameTheory.hessianYY g x y j l +
        fderiv ℝ (fun y' ↦ (GameTheory.hessianYY g x y' *ᵥ Δy) j) y
          (EuclideanSpace.single l 1)))

theorem acomAdamBlockR1_def (β₂ : ℝ) (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (Δx : Fin m → ℝ) (Δy : Fin n → ℝ) :
    acomAdamBlockR1 f g β₂ x y Δx Δy = Matrix.fromBlocks
      (Matrix.of fun i k ↦ 2 * β₂ * acomGradUpdateX f x y Δx i *
        (GameTheory.hessianXX f x y i k +
          fderiv ℝ (fun x' ↦ (GameTheory.hessianXX f x' y *ᵥ Δx) i) x
            (EuclideanSpace.single k 1)))
      (Matrix.of fun i l ↦ 2 * β₂ * acomGradUpdateX f x y Δx i *
        (GameTheory.hessianXY f x y i l +
          fderiv ℝ (fun y' ↦ (GameTheory.hessianXX f x y' *ᵥ Δx) i) y
            (EuclideanSpace.single l 1)))
      (Matrix.of fun j k ↦ 2 * β₂ * acomGradUpdateY g x y Δy j *
        (hessianYX g x y j k +
          fderiv ℝ (fun x' ↦ (GameTheory.hessianYY g x' y *ᵥ Δy) j) x
            (EuclideanSpace.single k 1)))
      (Matrix.of fun j l ↦ 2 * β₂ * acomGradUpdateY g x y Δy j *
        (GameTheory.hessianYY g x y j l +
          fderiv ℝ (fun y' ↦ (GameTheory.hessianYY g x y' *ᵥ Δy) j) y
            (EuclideanSpace.single l 1))) := by rfl

/-- At any stationary point `(xbar, ybar)` with `Δx = 0, Δy = 0`, `acomAdamBlockR1` vanishes. -/
theorem acomAdamBlockR1_eq_zero_at_stationary {xbar : EuclideanSpace ℝ (Fin m)}
    {ybar : EuclideanSpace ℝ (Fin n)} (hv0 : twoPlayerVectorField f g (xbar, ybar) = 0)
    (β₂ : ℝ) : acomAdamBlockR1 f g β₂ xbar ybar 0 0 = 0 := by
  rcases (twoPlayerVectorField_eq_zero_iff f g xbar ybar).mp hv0 with ⟨hgx0, hgy0⟩
  have hgx : ∀ i, acomGradUpdateX f xbar ybar 0 i = 0 := fun i ↦ by
    rw [acomGradUpdateX_zero, hgx0]; rfl
  have hgy : ∀ j, acomGradUpdateY g xbar ybar 0 j = 0 := fun j ↦ by
    rw [acomGradUpdateY_zero, hgy0]; rfl
  rw [acomAdamBlockR1_def]
  ext (_ | _) (_ | _) <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply, hgx, hgy, mul_zero, zero_mul]

/-- Top-left `(x, y, m_x, m_y)` momentum submatrix of the stationary limiting matrix
`acomAdamLimitingA`. -/
noncomputable def acomAdamMomentumBlock (h β₁ ε : ℝ)
    (xbar : EuclideanSpace ℝ (Fin m)) (ybar : EuclideanSpace ℝ (Fin n)) :
    Matrix ((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) ((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) ℝ :=
  Matrix.fromBlocks 0 ((1 / Real.sqrt ε) • 1)
    ((β₁ / h) • twoPlayerJacobian f g xbar ybar) ((-(β₁ / h)) • 1)

theorem acomAdamMomentumBlock_def (h β₁ ε : ℝ)
    (xbar : EuclideanSpace ℝ (Fin m)) (ybar : EuclideanSpace ℝ (Fin n)) :
    acomAdamMomentumBlock f g h β₁ ε xbar ybar = Matrix.fromBlocks 0 ((1 / Real.sqrt ε) • 1)
      ((β₁ / h) • twoPlayerJacobian f g xbar ybar) ((-(β₁ / h)) • 1) := by rfl

/-- Stationary limiting matrix `A` in `I + h A` for the frozen-increment (`Δx = 0, Δy = 0`)
ACOM-ADAM linearization. -/
noncomputable def acomAdamLimitingA (h β₁ β₂ ε : ℝ)
    (xbar : EuclideanSpace ℝ (Fin m)) (ybar : EuclideanSpace ℝ (Fin n)) :
    Matrix (((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) ⊕ (Fin m ⊕ Fin n))
      (((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) ⊕ (Fin m ⊕ Fin n)) ℝ :=
  Matrix.fromBlocks (acomAdamMomentumBlock f g h β₁ ε xbar ybar) 0 0 ((-(β₂ / h)) • 1)

theorem acomAdamLimitingA_def (h β₁ β₂ ε : ℝ)
    (xbar : EuclideanSpace ℝ (Fin m)) (ybar : EuclideanSpace ℝ (Fin n)) :
    acomAdamLimitingA f g h β₁ β₂ ε xbar ybar =
      Matrix.fromBlocks (acomAdamMomentumBlock f g h β₁ ε xbar ybar) 0 0 ((-(β₂ / h)) • 1) := by rfl

/-- Stationary block identity `I + h A = [[1, P₂, P₃], [Q₁, Q₂, 0], [R₁, 0, R₃]]` at
`(xbar, ybar, 0, 0, 0, 0)` when `twoPlayerVectorField f g (xbar, ybar) = 0` and `Δx = 0, Δy = 0`.
-/
theorem one_add_smul_acomAdamLimitingA_eq_blocks {h : ℝ} (hh : h ≠ 0) (β₁ β₂ ε : ℝ)
    {xbar : EuclideanSpace ℝ (Fin m)} {ybar : EuclideanSpace ℝ (Fin n)}
    (hv0 : twoPlayerVectorField f g (xbar, ybar) = 0) :
    1 + h • acomAdamLimitingA f g h β₁ β₂ ε xbar ybar = Matrix.fromBlocks
      (Matrix.fromBlocks 1 (acomAdamBlockP2 m n h ε 0 0)
        (acomAdamBlockQ1 f g β₁ xbar ybar 0 0) (acomAdamBlockQ2 m n β₁))
      (Matrix.of fun r c ↦ match r with
        | Sum.inl r₁ => acomAdamBlockP3 m n h ε 0 0 0 0 r₁ c | Sum.inr _ => 0)
      (Matrix.of fun r c ↦ match c with
        | Sum.inl c₁ => acomAdamBlockR1 f g β₂ xbar ybar 0 0 r c₁ | Sum.inr _ => 0)
      (acomAdamBlockR3 m n β₂) := by
  ext r c
  rw [acomAdamLimitingA_def, acomAdamMomentumBlock_def, acomAdamBlockP3_zero,
    acomAdamBlockQ1_zero, acomAdamBlockR1_eq_zero_at_stationary f g hv0 β₂]
  rcases r with ((_ | _) | (_ | _)) | (_ | _) <;> rcases c with ((_ | _) | (_ | _)) | (_ | _) <;>
    simp only [acomAdamBlockP2_def, acomAdamBlockQ2_def, acomAdamBlockR3_def,
      twoPlayerJacobian_def, Nat.cast_one, Matrix.add_apply, Matrix.smul_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Pi.zero_apply, smul_eq_mul, zero_add, ite_false, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq]
  all_goals try split_ifs
  all_goals field_simp [hh]
  all_goals ring

end MatrixBlocks

/-- Linear equivalence flattening `AdamIterate m n` onto standard block coordinates. -/
def adamLinearEquiv (m n : ℕ) : AdamIterate m n ≃ₗ[ℝ]
    ((((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) ⊕ (Fin m ⊕ Fin n)) → ℝ) where
  toFun q := Sum.elim (Sum.elim (Sum.elim q.1.ofLp q.2.1.ofLp) (Sum.elim q.2.2.1 q.2.2.2.1))
    (Sum.elim q.2.2.2.2.1 q.2.2.2.2.2)
  invFun w := (WithLp.toLp 2 (fun i ↦ w (Sum.inl (Sum.inl (Sum.inl i)))),
    WithLp.toLp 2 (fun j ↦ w (Sum.inl (Sum.inl (Sum.inr j)))),
    fun i ↦ w (Sum.inl (Sum.inr (Sum.inl i))), fun j ↦ w (Sum.inl (Sum.inr (Sum.inr j))),
    fun i ↦ w (Sum.inr (Sum.inl i)), fun j ↦ w (Sum.inr (Sum.inr j)))
  map_add' _ _ := by ext (((_ | _) | (_ | _)) | (_ | _)) <;> rfl
  map_smul' _ _ := by ext (((_ | _) | (_ | _)) | (_ | _)) <;> rfl
  left_inv q := by rcases q with ⟨_, _, _, _, _, _⟩; rfl
  right_inv _ := by ext (((_ | _) | (_ | _)) | (_ | _)) <;> rfl

theorem adamLinearEquiv_apply {m n : ℕ} (q : AdamIterate m n) : adamLinearEquiv m n q =
    Sum.elim (Sum.elim (Sum.elim q.1.ofLp q.2.1.ofLp) (Sum.elim q.2.2.1 q.2.2.2.1))
      (Sum.elim q.2.2.2.2.1 q.2.2.2.2.2) := by rfl

/-- Full `C^3` Fréchet derivative of `acomAdamMap f g h β₁ β₂ ε Δx Δy` at any point
`q ∈ adamDomain m n ε` and arbitrary `(Δx, Δy)`, matching the 3×3 block matrix
`[[1, P₂, P₃], [Q₁, Q₂, 0], [R₁, 0, R₃]]`. -/
theorem hasFDerivAt_acomAdamMap {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {h β₁ β₂ ε : ℝ} (Δx : Fin m → ℝ) (Δy : Fin n → ℝ)
    {q : AdamIterate m n} (hq : q ∈ adamDomain m n ε)
    (hf : ContDiffAt ℝ 3 f (q.1, q.2.1)) (hg : ContDiffAt ℝ 3 g (q.1, q.2.1)) :
    ∃ L : AdamIterate m n →L[ℝ] AdamIterate m n,
      HasFDerivAt (acomAdamMap f g h β₁ β₂ ε Δx Δy) L q ∧
        (adamLinearEquiv m n).conj L.toLinearMap = Matrix.toLin' (Matrix.fromBlocks
          (Matrix.fromBlocks 1 (acomAdamBlockP2 m n h ε q.2.2.2.2.1 q.2.2.2.2.2)
            (acomAdamBlockQ1 f g β₁ q.1 q.2.1 Δx Δy) (acomAdamBlockQ2 m n β₁))
          (Matrix.of fun r c ↦ match r with
            | Sum.inl r₁ =>
              acomAdamBlockP3 m n h ε q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 r₁ c
            | Sum.inr _ => 0)
          (Matrix.of fun r c ↦ match c with
            | Sum.inl c₁ => acomAdamBlockR1 f g β₂ q.1 q.2.1 Δx Δy r c₁
            | Sum.inr _ => 0)
          (acomAdamBlockR3 m n β₂)) := by
  rw [mem_adamDomain_iff] at hq
  let e := (adamLinearEquiv m n).toContinuousLinearEquiv
  let M := Matrix.fromBlocks
    (Matrix.fromBlocks 1 (acomAdamBlockP2 m n h ε q.2.2.2.2.1 q.2.2.2.2.2)
      (acomAdamBlockQ1 f g β₁ q.1 q.2.1 Δx Δy) (acomAdamBlockQ2 m n β₁))
    (Matrix.of fun r c ↦ match r with
      | Sum.inl r₁ => acomAdamBlockP3 m n h ε q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 r₁ c
      | Sum.inr _ => 0)
    (Matrix.of fun r c ↦ match c with
      | Sum.inl c₁ => acomAdamBlockR1 f g β₂ q.1 q.2.1 Δx Δy r c₁
      | Sum.inr _ => 0)
    (acomAdamBlockR3 m n β₂)
  let Mclm := (Matrix.toLin' M).toContinuousLinearMap
  let L := e.symm.toContinuousLinearMap.comp (Mclm.comp e.toContinuousLinearMap)
  let cCoord := fun idx ↦ (ContinuousLinearMap.proj idx).comp e.toContinuousLinearMap
  let pXY : AdamIterate m n →L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hinv_sqrt : ∀ (idxV) (ha : 0 < cCoord idxV q + ε), HasFDerivAt
      (fun r ↦ (Real.sqrt (cCoord idxV r + ε))⁻¹)
      ((-(1 / 2 : ℝ) * ((cCoord idxV q + ε) ^ ((3 : ℝ) / 2))⁻¹) • cCoord idxV) q :=
    fun idxV ha ↦ by
      have hderiv := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ))
        (Or.inl ha.ne')).comp_hasFDerivAt q ((cCoord idxV).hasFDerivAt.add_const ε)
      have hev : (fun r ↦ (Real.sqrt (cCoord idxV r + ε))⁻¹) =ᶠ[𝓝 q]
          fun r ↦ (cCoord idxV r + ε) ^ (-(1 / 2 : ℝ)) := by
        have hpos_ev : ∀ᶠ r in 𝓝 q, 0 < cCoord idxV r + ε :=
          ((cCoord idxV).continuous.add continuous_const).continuousAt.eventually
            (Ioi_mem_nhds ha)
        refine hpos_ev.mono fun r hr ↦ ?_
        dsimp only
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hr.le]
      have hexp : -(1 / 2 : ℝ) - 1 = -((3 : ℝ) / 2) := by norm_num
      refine (hderiv.congr_of_eventuallyEq hev).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [smul_apply, smul_eq_mul, hexp, Real.rpow_neg ha.le]
  have hstep : ∀ (idxM idxV) (ha : 0 < cCoord idxV q + ε), HasFDerivAt
      (fun r ↦ h * cCoord idxM r / Real.sqrt (cCoord idxV r + ε))
      ((h / Real.sqrt (cCoord idxV q + ε)) • cCoord idxM +
        (-(h * cCoord idxM q) / (2 * (cCoord idxV q + ε) ^ ((3 : ℝ) / 2))) • cCoord idxV) q :=
    fun idxM idxV ha ↦ by
      have hmul := ((cCoord idxM).hasFDerivAt.const_mul h).mul (hinv_sqrt idxV ha)
      refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦
        (div_eq_mul_inv _ _).symm)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
  have he : ∀ r, e r = adamLinearEquiv m n r := fun _ ↦ rfl
  have hc : ∀ idx r, cCoord idx r = adamLinearEquiv m n r idx := fun _ _ ↦ rfl
  have hpXY : ∀ r, pXY r = (r.1, r.2.1) := fun _ ↦ rfl
  have hcoord : ∀ idx {u : AdamIterate m n → ℝ} {u' : AdamIterate m n →L[ℝ] ℝ}, HasFDerivAt u u' q →
      (∀ r, e (acomAdamMap f g h β₁ β₂ ε Δx Δy r) idx = u r) →
      (∀ w, u' w = (M *ᵥ adamLinearEquiv m n w) idx) →
      HasFDerivAt (fun r ↦ e (acomAdamMap f g h β₁ β₂ ε Δx Δy r) idx)
        ((ContinuousLinearMap.proj idx).comp (Mclm.comp e.toContinuousLinearMap)) q :=
    fun _ _ _ hu heq hlin ↦
      (hu.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)).congr_fderiv
        (ContinuousLinearMap.ext hlin)
  have hpi : HasFDerivAt (fun r ↦ e (acomAdamMap f g h β₁ β₂ ε Δx Δy r))
      (Mclm.comp e.toContinuousLinearMap) q := by
    rw [show Mclm.comp e.toContinuousLinearMap = ContinuousLinearMap.pi fun idx ↦
        (ContinuousLinearMap.proj idx).comp (Mclm.comp e.toContinuousLinearMap) from
      ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ rfl]
    refine hasFDerivAt_pi.mpr fun idx ↦ ?_
    rcases idx with ((i | j) | (i | j)) | (i | j)
    · refine hcoord _ ((cCoord (Sum.inl (Sum.inl (Sum.inl i)))).hasFDerivAt.add
        (hstep (Sum.inl (Sum.inr (Sum.inl i))) (Sum.inr (Sum.inl i)) (hq.1 i)))
        (fun _ ↦ by simp [he, hc, adamLinearEquiv_apply]) fun w ↦ ?_
      simp only [add_apply, smul_apply, smul_eq_mul, hc, M, Matrix.fromBlocks_mulVec,
        acomAdamBlockP2_def, Matrix.one_mulVec, Matrix.mulVec_diagonal, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, adamLinearEquiv_apply]
      simp only [mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, acomAdamBlockP3_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_const_zero,
        add_zero]
      rw [Finset.sum_eq_single i (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
        (fun h ↦ absurd (Finset.mem_univ i) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      ring
    · refine hcoord _ ((cCoord (Sum.inl (Sum.inl (Sum.inr j)))).hasFDerivAt.add
        (hstep (Sum.inl (Sum.inr (Sum.inr j))) (Sum.inr (Sum.inr j)) (hq.2 j)))
        (fun _ ↦ by simp [he, hc, adamLinearEquiv_apply]) fun w ↦ ?_
      simp only [add_apply, smul_apply, smul_eq_mul, hc, M, Matrix.fromBlocks_mulVec,
        acomAdamBlockP2_def, Matrix.one_mulVec, Matrix.mulVec_diagonal, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, adamLinearEquiv_apply]
      simp only [mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, acomAdamBlockP3_def, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_const_zero,
        zero_add]
      rw [Finset.sum_eq_single j (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
        (fun h ↦ absurd (Finset.mem_univ j) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      ring
    · rcases hasFDerivAt_acomGradUpdateX hf Δx i with ⟨Lgx, hLgx, hLgx_eval⟩
      have hdu := hLgx.comp q pXY.hasFDerivAt
      refine hcoord _ (((cCoord (Sum.inl (Sum.inr (Sum.inl i)))).hasFDerivAt.const_mul
        (1 - β₁)).add (hdu.const_mul β₁))
        (fun _ ↦ by simp [he, hc, hpXY, adamLinearEquiv_apply]) fun w ↦ ?_
      simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, hpXY, hc, M,
        Matrix.fromBlocks_mulVec, acomAdamBlockQ1_def, acomAdamBlockQ2_def, Matrix.smul_mulVec,
        Matrix.one_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inr,
        Pi.add_apply, Pi.smul_apply, adamLinearEquiv_apply]
      rw [hLgx_eval (w.1, w.2.1)]
      simp only [mulVec, dotProduct, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero,
        Finset.mul_sum, mul_add]
      rw [add_comm ((1 - β₁) * w.2.2.1 i)]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ ↦ by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)) rfl
    · rcases hasFDerivAt_acomGradUpdateY hg Δy j with ⟨Lgy, hLgy, hLgy_eval⟩
      have hdu := hLgy.comp q pXY.hasFDerivAt
      refine hcoord _ (((cCoord (Sum.inl (Sum.inr (Sum.inr j)))).hasFDerivAt.const_mul
        (1 - β₁)).add (hdu.const_mul β₁))
        (fun _ ↦ by simp [he, hc, hpXY, adamLinearEquiv_apply]) fun w ↦ ?_
      simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, hpXY, hc, M,
        Matrix.fromBlocks_mulVec, acomAdamBlockQ1_def, acomAdamBlockQ2_def, Matrix.smul_mulVec,
        Matrix.one_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inr,
        Pi.add_apply, Pi.smul_apply, adamLinearEquiv_apply]
      rw [hLgy_eval (w.1, w.2.1)]
      simp only [mulVec, dotProduct, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero,
        Finset.mul_sum, mul_add]
      rw [add_comm ((1 - β₁) * w.2.2.2.1 j)]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ ↦ by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)) rfl
    · rcases hasFDerivAt_acomGradUpdateX hf Δx i with ⟨Lgx, hLgx, hLgx_eval⟩
      have hdu := hLgx.comp q pXY.hasFDerivAt
      refine hcoord _ (((cCoord (Sum.inr (Sum.inl i))).hasFDerivAt.const_mul (1 - β₂)).add
        ((hdu.pow 2).const_mul β₂))
        (fun _ ↦ by simp [he, hc, hpXY, adamLinearEquiv_apply]) fun w ↦ ?_
      simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        Function.comp_apply, hpXY, hc, M, Matrix.fromBlocks_mulVec, acomAdamBlockR3_def,
        Matrix.smul_mulVec, Matrix.one_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl,
        Sum.elim_inr, Pi.add_apply, Pi.smul_apply, adamLinearEquiv_apply]
      rw [hLgx_eval (w.1, w.2.1)]
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, acomAdamBlockR1_def,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, mul_add, add_mul, Finset.mul_sum,
        nsmul_eq_mul, show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]
      rw [add_comm ((1 - β₂) * w.2.2.2.2.1 i)]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ ↦ by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)) rfl
    · rcases hasFDerivAt_acomGradUpdateY hg Δy j with ⟨Lgy, hLgy, hLgy_eval⟩
      have hdu := hLgy.comp q pXY.hasFDerivAt
      refine hcoord _ (((cCoord (Sum.inr (Sum.inr j))).hasFDerivAt.const_mul (1 - β₂)).add
        ((hdu.pow 2).const_mul β₂))
        (fun _ ↦ by simp [he, hc, hpXY, adamLinearEquiv_apply]) fun w ↦ ?_
      simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        Function.comp_apply, hpXY, hc, M, Matrix.fromBlocks_mulVec, acomAdamBlockR3_def,
        Matrix.smul_mulVec, Matrix.one_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr,
        Pi.add_apply, Pi.smul_apply, adamLinearEquiv_apply]
      rw [hLgy_eval (w.1, w.2.1)]
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, acomAdamBlockR1_def,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, mul_add, add_mul, Finset.mul_sum,
        nsmul_eq_mul, show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]
      rw [add_comm ((1 - β₂) * w.2.2.2.2.2 j)]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ ↦ by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)) rfl
  refine ⟨L, (e.symm.toContinuousLinearMap.hasFDerivAt.comp q hpi).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ (e.symm_apply_apply _).symm), LinearMap.ext fun w ↦ ?_⟩
  rw [LinearEquiv.conj_apply]
  change adamLinearEquiv m n ((adamLinearEquiv m n).symm (Mclm
    (adamLinearEquiv m n ((adamLinearEquiv m n).symm w)))) = Matrix.toLin' M w
  simp only [LinearEquiv.apply_symm_apply]; rfl

private lemma one_add_smul_acomAdamLimitingA_mulVec {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ) {h : ℝ} (hh : h ≠ 0)
    (β₁ β₂ ε : ℝ) (xbar : EuclideanSpace ℝ (Fin m)) (ybar : EuclideanSpace ℝ (Fin n))
    (w : AdamIterate m n) :
    (1 + h • acomAdamLimitingA f g h β₁ β₂ ε xbar ybar) *ᵥ adamLinearEquiv m n w = Sum.elim
      (Sum.elim (Sum.elim (fun i ↦ w.1.ofLp i + (h / Real.sqrt ε) * w.2.2.1 i)
          (fun j ↦ w.2.1.ofLp j + (h / Real.sqrt ε) * w.2.2.2.1 j))
        (Sum.elim (fun i ↦ (1 - β₁) * w.2.2.1 i + β₁ *
            ((GameTheory.hessianXX f xbar ybar *ᵥ w.1.ofLp) i +
              (GameTheory.hessianXY f xbar ybar *ᵥ w.2.1.ofLp) i))
          (fun j ↦ (1 - β₁) * w.2.2.2.1 j + β₁ * ((hessianYX g xbar ybar *ᵥ w.1.ofLp) j +
            (GameTheory.hessianYY g xbar ybar *ᵥ w.2.1.ofLp) j))))
      (Sum.elim (fun i ↦ (1 - β₂) * w.2.2.2.2.1 i) (fun j ↦ (1 - β₂) * w.2.2.2.2.2 j)) := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, acomAdamLimitingA_def,
    acomAdamMomentumBlock_def, twoPlayerJacobian_def, adamLinearEquiv_apply]
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    zero_add, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr]
  ext (((i | j) | (i | j)) | (i | j)) <;>
    simp only [Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, smul_eq_mul] <;>
    field_simp [hh] <;> ring

/-- Exact `C^2` stationary Fréchet derivative of the frozen-increment map
`acomAdamMap f g h β₁ β₂ ε 0 0` at `(xbar, ybar, 0, 0, 0, 0)`, equal to
`1 + h • acomAdamLimitingA`. -/
theorem hasFDerivAt_acomAdamMap_at_stationary {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {h β₁ β₂ ε : ℝ} {xbar : EuclideanSpace ℝ (Fin m)} {ybar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (xbar, ybar)) (hg : ContDiffAt ℝ 2 g (xbar, ybar))
    (hv0 : twoPlayerVectorField f g (xbar, ybar) = 0) (hh : h ≠ 0) (hε : 0 < ε) :
    ∃ L : AdamIterate m n →L[ℝ] AdamIterate m n,
      HasFDerivAt (acomAdamMap f g h β₁ β₂ ε 0 0) L (xbar, ybar, 0, 0, 0, 0) ∧
      (adamLinearEquiv m n).conj L.toLinearMap =
        Matrix.toLin' (1 + h • acomAdamLimitingA f g h β₁ β₂ ε xbar ybar) := by
  rcases (twoPlayerVectorField_eq_zero_iff f g xbar ybar).mp hv0 with ⟨hgx0, hgy0⟩
  let q₀ : AdamIterate m n := (xbar, ybar, 0, 0, 0, 0)
  let e := (adamLinearEquiv m n).toContinuousLinearEquiv
  let M := 1 + h • acomAdamLimitingA f g h β₁ β₂ ε xbar ybar
  let Mclm := (Matrix.toLin' M).toContinuousLinearMap
  let L := e.symm.toContinuousLinearMap.comp (Mclm.comp e.toContinuousLinearMap)
  let cCoord := fun idx ↦ (ContinuousLinearMap.proj idx).comp e.toContinuousLinearMap
  let pXY : AdamIterate m n →L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hMv := one_add_smul_acomAdamLimitingA_mulVec f g hh β₁ β₂ ε xbar ybar
  have hsq_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hstep (idxM idxV) (hm0 : cCoord idxM q₀ = 0) (hv0' : cCoord idxV q₀ = 0) :
      HasFDerivAt (fun r : AdamIterate m n ↦ h * cCoord idxM r / Real.sqrt (cCoord idxV r + ε))
        ((h / Real.sqrt ε) • cCoord idxM) q₀ := by
    have hv_diff : DifferentiableAt ℝ (fun r ↦ (Real.sqrt (cCoord idxV r + ε))⁻¹) q₀ :=
      (((cCoord idxV).differentiableAt.add_const ε).sqrt (by simp [hv0', hε.ne'])).inv
        (by simp [hv0', hsq_ne])
    refine ((((cCoord idxM).hasFDerivAt (x := q₀)).const_mul h |>.mul
      hv_diff.hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦
        (div_eq_mul_inv _ _).symm)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ ?_)
    simp only [hm0, hv0', mul_zero, zero_add, zero_smul, smul_apply, smul_eq_mul]; ring
  have hdgX := fun i : Fin m ↦ HasFDerivAt.comp q₀ (hasFDerivAt_gradXVec hf i) pXY.hasFDerivAt
  have hdgY := fun j : Fin n ↦ HasFDerivAt.comp q₀ (hasFDerivAt_gradYVec hg j) pXY.hasFDerivAt
  have hcoord (idx) {u : AdamIterate m n → ℝ} {u' : AdamIterate m n →L[ℝ] ℝ}
      (hu : HasFDerivAt u u' q₀) (heq : ∀ r, e (acomAdamMap f g h β₁ β₂ ε 0 0 r) idx = u r)
      (hlin : ∀ w, u' w = (M *ᵥ adamLinearEquiv m n w) idx) :
      HasFDerivAt (fun r ↦ e (acomAdamMap f g h β₁ β₂ ε 0 0 r) idx)
        ((ContinuousLinearMap.proj idx).comp (Mclm.comp e.toContinuousLinearMap)) q₀ :=
    (hu.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)).congr_fderiv
      (ContinuousLinearMap.ext hlin)
  have hpi : HasFDerivAt (fun r ↦ e (acomAdamMap f g h β₁ β₂ ε 0 0 r))
      (Mclm.comp e.toContinuousLinearMap) q₀ := by
    rw [show Mclm.comp e.toContinuousLinearMap = ContinuousLinearMap.pi fun idx ↦
        (ContinuousLinearMap.proj idx).comp (Mclm.comp e.toContinuousLinearMap) from
      ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ rfl]
    refine hasFDerivAt_pi.mpr fun idx ↦ ?_; rcases idx with ((i | j) | (i | j)) | (i | j)
    · exact hcoord _ ((cCoord (Sum.inl (Sum.inl (Sum.inl i)))).hasFDerivAt.add
        (hstep (Sum.inl (Sum.inr (Sum.inl i))) (Sum.inr (Sum.inl i)) rfl rfl)) (fun _ ↦ rfl)
        fun w ↦ by rw [hMv]; simp [cCoord, e, adamLinearEquiv]
    · exact hcoord _ ((cCoord (Sum.inl (Sum.inl (Sum.inr j)))).hasFDerivAt.add
        (hstep (Sum.inl (Sum.inr (Sum.inr j))) (Sum.inr (Sum.inr j)) rfl rfl)) (fun _ ↦ rfl)
        fun w ↦ by rw [hMv]; simp [cCoord, e, adamLinearEquiv]
    · refine hcoord _ ((((cCoord (Sum.inl (Sum.inr (Sum.inl i)))).hasFDerivAt).const_mul
        (1 - β₁)).add ((hdgX i).const_mul β₁))
        (fun _ ↦ by simp [e, cCoord, pXY, adamLinearEquiv_apply]) fun w ↦ ?_
      rw [hMv]; simp only [add_apply, smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr]
      erw [gradXVec_fderiv_apply hf i (w.1, w.2.1)]
      simp [cCoord, e, adamLinearEquiv_apply, Matrix.mulVec, dotProduct, mul_comm]
    · refine hcoord _ ((((cCoord (Sum.inl (Sum.inr (Sum.inr j)))).hasFDerivAt).const_mul
        (1 - β₁)).add ((hdgY j).const_mul β₁))
        (fun _ ↦ by simp [e, cCoord, pXY, adamLinearEquiv_apply]) fun w ↦ ?_
      rw [hMv]; simp only [add_apply, smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr]
      erw [gradYVec_fderiv_apply hg j (w.1, w.2.1)]
      simp [cCoord, e, adamLinearEquiv_apply, Matrix.mulVec, dotProduct, mul_comm]
    · refine hcoord _ ((((cCoord (Sum.inr (Sum.inl i))).hasFDerivAt).const_mul (1 - β₂)).add
        (((hdgX i).pow 2).const_mul β₂))
        (fun _ ↦ by simp [e, cCoord, pXY, adamLinearEquiv_apply]) fun w ↦ ?_
      rw [hMv]; simp [Function.comp_apply, pXY, q₀, show (∇ (fun x' ↦ f (x', ybar)) xbar).ofLp i = 0
        by simpa [gradXVec_apply] using congrFun hgx0 i, cCoord, e, adamLinearEquiv_apply]
    · refine hcoord _ ((((cCoord (Sum.inr (Sum.inr j))).hasFDerivAt).const_mul (1 - β₂)).add
        (((hdgY j).pow 2).const_mul β₂))
        (fun _ ↦ by simp [e, cCoord, pXY, adamLinearEquiv_apply]) fun w ↦ ?_
      rw [hMv]; simp [Function.comp_apply, pXY, q₀, show (∇ (fun y' ↦ g (xbar, y')) ybar).ofLp j = 0
        by simpa [gradYVec_apply] using congrFun hgy0 j, cCoord, e, adamLinearEquiv_apply]
  refine ⟨L, (e.symm.toContinuousLinearMap.hasFDerivAt.comp q₀ hpi).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ (e.symm_apply_apply _).symm),
    LinearMap.ext fun _ ↦ by simp [L, e, Mclm, M, LinearEquiv.conj_apply]⟩

/-! ### Part 3: Quadratic Spectral Pencil, Strong-Coupling Non-Hurwitz Theorem, & Convergence -/

private lemma mem_complexifiedSpectrum_toLin'_iff_det_eq_zero {α : Type*} [Fintype α]
    [DecidableEq α] (M : Matrix α α ℝ) (z : ℂ) :
    z ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' M) ↔
      (Matrix.scalar α z - M.map (algebraMap ℝ ℂ)).det = 0 := by
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, Polynomial.aeval_def,
    Polynomial.eval₂_eq_eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly]

section SpectralPencil
variable {m n : ℕ} (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)

/-- Block-diagonal eigenvalue decomposition of `acomAdamLimitingA`. -/
theorem mem_complexifiedSpectrum_acomAdamLimitingA (h β₁ β₂ ε : ℝ)
    (xbar : EuclideanSpace ℝ (Fin m)) (ybar : EuclideanSpace ℝ (Fin n)) (μ : ℂ) :
    μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' (acomAdamLimitingA f g h β₁ β₂ ε xbar ybar)) ↔
      μ ∈ Dynamics.complexifiedSpectrum
          (Matrix.toLin' (acomAdamMomentumBlock f g h β₁ ε xbar ybar)) ∨
        (Nonempty (Fin m ⊕ Fin n) ∧ μ = (-(β₂ / h) : ℝ)) := by
  rw [acomAdamLimitingA_def, mem_complexifiedSpectrum_fromBlocks_zero,
    mem_complexifiedSpectrum_smul_one_iff]

/-- Quadratic spectral pencil of `acomAdamMomentumBlock`: for `h ≠ 0`, `β₁ ≠ 0`, and `0 < ε`, `μ`
lies in the complexified spectrum of `acomAdamMomentumBlock` if and only if
`μ^2 + (β₁/h)μ - (β₁/(h√ε))ν = 0` for some complexified eigenvalue `ν` of `V'(x̄, ȳ)`. -/
theorem mem_complexifiedSpectrum_acomAdamMomentumBlock_iff {h β₁ ε : ℝ}
    (hh : h ≠ 0) (hβ₁ : β₁ ≠ 0) (hε : 0 < ε)
    (xbar : EuclideanSpace ℝ (Fin m)) (ybar : EuclideanSpace ℝ (Fin n)) (μ : ℂ) :
    μ ∈ Dynamics.complexifiedSpectrum
        (Matrix.toLin' (acomAdamMomentumBlock f g h β₁ ε xbar ybar)) ↔
      ∃ ν ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' (twoPlayerJacobian f g xbar ybar)),
        μ ^ 2 + ((β₁ / h : ℝ) : ℂ) * μ - ((β₁ / (h * Real.sqrt ε) : ℝ) : ℂ) * ν = 0 := by
  rw [mem_complexifiedSpectrum_toLin'_iff_det_eq_zero]
  let N := Fin m ⊕ Fin n; let Jℂ := (twoPlayerJacobian f g xbar ybar).map (algebraMap ℝ ℂ)
  let a : ℂ := ((1 / Real.sqrt ε : ℝ) : ℂ); let b : ℂ := ((β₁ / h : ℝ) : ℂ)
  have hsq_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (one_div_ne_zero hsq_ne)
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hβ₁ hh)
  have hab_ne : a * b ≠ 0 := mul_ne_zero ha hb
  have hab : a * b = ((β₁ / (h * Real.sqrt ε) : ℝ) : ℂ) := by
    dsimp only [a, b]; push_cast; field_simp [hh, hsq_ne]
  let K := Matrix.scalar (N ⊕ N) μ -
    (acomAdamMomentumBlock f g h β₁ ε xbar ybar).map (algebraMap ℝ ℂ)
  have hK : K = Matrix.fromBlocks (μ • (1 : Matrix N N ℂ)) ((-a) • 1)
      ((-b) • Jℂ) ((μ + b) • 1) := by
    ext (r | r) (c | c) <;> by_cases hrc : r = c <;>
      simp [K, acomAdamMomentumBlock_def, Jℂ, a, b, hrc, Matrix.scalar_apply, div_eq_mul_inv]
  let L₁ : Matrix (N ⊕ N) (N ⊕ N) ℂ := Matrix.fromBlocks 1 0 (((μ + b) / a) • 1) 1
  let R₁ : Matrix (N ⊕ N) (N ⊕ N) ℂ := Matrix.fromBlocks 0 1 (-1) 0
  have hR₁_det_ne : R₁.det ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have h1 : (R₁ * Matrix.fromBlocks 0 (-1) 1 0).det = (1 : Matrix (N ⊕ N) (N ⊕ N) ℂ).det :=
      congrArg Matrix.det (by simp [R₁, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one])
    rwa [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  let w : ℂ := (μ ^ 2 + b * μ) / (a * b)
  have hprod : L₁ * K * R₁ =
      Matrix.fromBlocks (a • (1 : Matrix N N ℂ)) (μ • 1) 0 (b • (Matrix.scalar N w - Jℂ)) := by
    rw [hK]; simp only [L₁, R₁, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, Matrix.mul_smul]
    ext (r | r) (c | c)
    · by_cases hrc : r = c <;> simp [hrc]
    · by_cases hrc : r = c <;> simp [hrc]
    · by_cases hrc : r = c
      · subst hrc; simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.neg_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul, ite_true]
        field_simp [ha]; ring
      · simp [hrc]
    · by_cases hrc : r = c
      · subst hrc; simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
          smul_eq_mul, ite_true, w]; field_simp [ha, hb]; ring
      · simp [hrc, Matrix.scalar_apply]
  have hK_iff : K.det = 0 ↔ (Matrix.scalar N w - Jℂ).det = 0 := by
    have hLK : (L₁ * K * R₁).det = 0 ↔ K.det = 0 := by
      rw [Matrix.det_mul, Matrix.det_mul, show L₁.det = 1 by simp [L₁], one_mul, mul_eq_zero]
      exact ⟨fun h ↦ h.resolve_right hR₁_det_ne, Or.inl⟩
    rw [← hLK, hprod, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one, mul_one,
      Matrix.det_smul, mul_eq_zero, mul_eq_zero]
    exact ⟨fun h ↦ (h.resolve_left (pow_ne_zero _ ha)).resolve_left (pow_ne_zero _ hb),
      fun h ↦ Or.inr (Or.inr h)⟩
  change K.det = 0 ↔ _; rw [hK_iff]
  refine ⟨fun hw0 ↦ ⟨w, (mem_complexifiedSpectrum_toLin'_iff_det_eq_zero _ w).mpr hw0, ?_⟩,
    fun ⟨ν, hν_mem, hν_eq⟩ ↦ ?_⟩
  · dsimp only [w]; rw [← hab, mul_div_cancel₀ _ hab_ne, sub_self]
  · have hν_w : ν = w := by
      rw [← hab] at hν_eq; dsimp only [w]; rw [eq_div_iff hab_ne]; linear_combination -hν_eq
    exact hν_w ▸ (mem_complexifiedSpectrum_toLin'_iff_det_eq_zero _ ν).mp hν_mem
end SpectralPencil

private noncomputable def quadCoupledPayoff (c : ℝ)
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -(1 / 2 : ℝ) * (p.1.ofLp 0) ^ 2 + c * (p.1.ofLp 0) * (p.2.ofLp 0) +
    (1 / 2 : ℝ) * (p.2.ofLp 0) ^ 2

private lemma contDiff_quadCoupledPayoff (c : ℝ) : ContDiff ℝ ⊤ (quadCoupledPayoff c) := by
  change ContDiff ℝ ⊤ fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
    -(1 / 2 : ℝ) * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) p.1) ^ 2 +
      c * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) p.1 *
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) p.2 +
      (1 / 2 : ℝ) * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) p.2) ^ 2
  fun_prop

private lemma slice_sq_fderiv (a : ℝ) (e₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :
    fderiv ℝ (fun z ↦ a * (e₀ z) ^ 2) = ((2 * a) • e₀).smulRight e₀ := funext fun z ↦
  ((((e₀.hasFDerivAt (x := z)).pow 2).const_mul a).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring)).fderiv

private lemma quadCoupledPayoff_props (c : ℝ) :
    twoPlayerVectorField (quadCoupledPayoff c) (fun p ↦ -quadCoupledPayoff c p) (0, 0) = 0 ∧
      GameTheory.hessianXX (quadCoupledPayoff c) 0 0 = -1 ∧
      GameTheory.hessianYY (quadCoupledPayoff c) 0 0 = 1 ∧
      GameTheory.hessianXY (quadCoupledPayoff c) 0 0 = c • 1 ∧
      GameTheory.IsQuadNegDef (GameTheory.zeroSumJacobian (quadCoupledPayoff c) 0 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let L₁ := e₀.comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
  let L₂ := e₀.comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
  let H := (-L₁ + c • L₂).smulRight L₁ + (c • L₁ + L₂).smulRight L₂
  have hfd_all : fderiv ℝ (quadCoupledPayoff c) = H := funext fun p ↦
    ((((((L₁.hasFDerivAt (x := p)).pow 2).const_mul (-(1 / 2 : ℝ))).add
      (((L₁.hasFDerivAt (x := p)).const_mul c).mul (L₂.hasFDerivAt (x := p)))).add
      (((L₂.hasFDerivAt (x := p)).pow 2).const_mul (1 / 2 : ℝ))).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by
        simp only [H, L₁, L₂, e₀, add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', EuclideanSpace.coe_proj, smul_eq_mul]; ring)).fderiv
  have hfdx : fderiv ℝ (fun x' : EuclideanSpace ℝ (Fin 1) ↦ quadCoupledPayoff c (x', 0)) =
      ((-1 : ℝ) • e₀).smulRight e₀ := by
    rw [show (fun z ↦ quadCoupledPayoff c (z, 0)) = fun z ↦ -(1 / 2 : ℝ) * (e₀ z) ^ 2 from
      funext fun z ↦ by simp [quadCoupledPayoff, e₀], slice_sq_fderiv]; norm_num
  have hfdy : fderiv ℝ (fun y' : EuclideanSpace ℝ (Fin 1) ↦ quadCoupledPayoff c (0, y')) =
      ((1 : ℝ) • e₀).smulRight e₀ := by
    rw [show (fun z ↦ quadCoupledPayoff c (0, z)) = fun z ↦ (1 / 2 : ℝ) * (e₀ z) ^ 2 from
      funext fun z ↦ by simp [quadCoupledPayoff, e₀], slice_sq_fderiv]; norm_num
  have hxx : GameTheory.hessianXX (quadCoupledPayoff c) 0 0 = -1 := by
    ext i k; fin_cases i; fin_cases k; rw [GameTheory.hessianXX_def,
      Optimization.hessianMatrix_apply, hfdx, (((-1 : ℝ) • e₀).smulRight e₀).hasFDerivAt.fderiv]
    simp [e₀]
  have hyy : GameTheory.hessianYY (quadCoupledPayoff c) 0 0 = 1 := by
    ext j l; fin_cases j; fin_cases l; rw [GameTheory.hessianYY_def,
      Optimization.hessianMatrix_apply, hfdy, (((1 : ℝ) • e₀).smulRight e₀).hasFDerivAt.fderiv]
    simp [e₀]
  have hpos1 : GameTheory.IsQuadPosDef (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    (GameTheory.isQuadPosDef_iff 1).mpr fun w hw ↦ by
      simp only [dotProduct, Matrix.one_mulVec, Fin.sum_univ_one]
      exact mul_self_pos.mpr fun h0 ↦ hw (funext fun j ↦ Subsingleton.elim j 0 ▸ h0)
  refine ⟨?_, hxx, hyy, ?_, (GameTheory.isQuadNegDef_zeroSumJacobian_iff _ 0 0).mpr
    ⟨hxx ▸ (GameTheory.isQuadNegDef_neg_iff 1).mpr hpos1, hyy ▸ hpos1⟩⟩
  · rw [twoPlayerVectorField_zeroSum]
    exact Prod.ext (by rw [GameTheory.zeroSumVectorField_fst, gradient, hfdx]; simp)
      (by rw [GameTheory.zeroSumVectorField_snd, gradient, hfdy]; simp)
  · ext i j; fin_cases i; fin_cases j
    rw [GameTheory.hessianXY_apply, hfd_all, H.hasFDerivAt.fderiv]; simp [H, L₁, L₂, e₀]

private lemma mem_complexifiedSpectrum_quadCoupledPayoff_iff (c : ℝ) (ν : ℂ) :
    ν ∈ Dynamics.complexifiedSpectrum
        (Matrix.toLin' (GameTheory.zeroSumJacobian (quadCoupledPayoff c) 0 0)) ↔
      (ν + 1) ^ 2 + (c : ℂ) ^ 2 = 0 := by
  rcases quadCoupledPayoff_props c with ⟨_, hxx, hyy, hxy, _⟩
  let e : (Fin 1 ⊕ Fin 1) ≃ Fin 2 := finSumFinEquiv
  let J := GameTheory.zeroSumJacobian (quadCoupledPayoff c) 0 0; let M₂ := J.submatrix e.symm e.symm
  rcases (show M₂ 0 0 = -1 ∧ M₂ 0 1 = c ∧ M₂ 1 0 = -c ∧ M₂ 1 1 = -1 by
    change J (Sum.inl 0) (Sum.inl 0) = -1 ∧ J (Sum.inl 0) (Sum.inr 0) = c ∧
      J (Sum.inr 0) (Sum.inl 0) = -c ∧ J (Sum.inr 0) (Sum.inr 0) = -1
    simp [J, GameTheory.zeroSumJacobian_def, hxx, hyy, hxy]) with ⟨h00, h01, h10, h11⟩
  have htr : M₂.trace = -2 := by rw [Matrix.trace_fin_two, h00, h11]; norm_num
  have hdet : M₂.det = 1 + c ^ 2 := by rw [Matrix.det_fin_two, h00, h01, h10, h11]; ring
  rw [← Dynamics.complexifiedSpectrum_toLin'_submatrix_equiv _ e.symm,
    Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, Matrix.charpoly_fin_two, htr, hdet]
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
  push_cast; constructor <;> intro h <;> linear_combination h

/-- Strongly coupled zero-sum payoff `f(x, y) = -(1/2) x₀^2 + 5 x₀ y₀ + (1/2) y₀^2` on `ℝ^1 × ℝ^1`
witnessing non-Hurwitz `acomAdamLimitingA` despite negative-definite `V'`. -/
noncomputable def strongBilinearPayoff
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -(1 / 2 : ℝ) * (p.1.ofLp 0) ^ 2 + 5 * (p.1.ofLp 0) * (p.2.ofLp 0) +
    (1 / 2 : ℝ) * (p.2.ofLp 0) ^ 2

theorem strongBilinearPayoff_def (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    strongBilinearPayoff p = -(1 / 2 : ℝ) * (p.1.ofLp 0) ^ 2 +
      5 * (p.1.ofLp 0) * (p.2.ofLp 0) + (1 / 2 : ℝ) * (p.2.ofLp 0) ^ 2 := by rfl

@[simp] theorem strongBilinearPayoff_apply (x y : EuclideanSpace ℝ (Fin 1)) :
    strongBilinearPayoff (x, y) = -(1 / 2 : ℝ) * (x.ofLp 0) ^ 2 +
      5 * (x.ofLp 0) * (y.ofLp 0) + (1 / 2 : ℝ) * (y.ofLp 0) ^ 2 := by rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `strongBilinearPayoff`. -/
theorem contDiff_strongBilinearPayoff : ContDiff ℝ ⊤ strongBilinearPayoff :=
  contDiff_quadCoupledPayoff 5

private lemma toLin'_one_add_smul {α : Type*} [Fintype α] [DecidableEq α] (h : ℝ)
    (A : Matrix α α ℝ) : Matrix.toLin' (1 + h • A) = LinearMap.id + h • Matrix.toLin' A := by
  ext; simp

/-- Non-Hurwitz counterexample for `acomAdamLimitingA`: at `(0, 0)` for `strongBilinearPayoff` with
`(h, β₁, β₂, ε) = (1, 1, 1/2, 1/9)`, `(0, 0)` is a strict local Nash equilibrium with negative
definite `V'(0, 0)`, yet `2 + 3i ∈ σ_ℂ(acomAdamLimitingA)` (`Re > 0`). -/
theorem acomAdamLimitingA_not_hurwitz_of_strong_coupling :
    GameTheory.IsStrictLocalNashEq strongBilinearPayoff 0 0 ∧
      GameTheory.IsQuadNegDef (GameTheory.zeroSumJacobian strongBilinearPayoff 0 0) ∧
      (2 + 3 * Complex.I : ℂ) ∈ Dynamics.complexifiedSpectrum (Matrix.toLin'
        (acomAdamLimitingA strongBilinearPayoff (fun p ↦ -strongBilinearPayoff p)
          1 1 (1 / 2) (1 / 9) 0 0)) ∧
      0 < (2 + 3 * Complex.I : ℂ).re ∧
      ¬ Dynamics.IsDiscreteAttractingPt (acomAdamMap strongBilinearPayoff
        (fun p ↦ -strongBilinearPayoff p) 1 1 (1 / 2) (1 / 9) 0 0) (0, 0, 0, 0, 0, 0) := by
  let f₀ := strongBilinearPayoff; let g₀ := fun p ↦ -f₀ p; have h5 : f₀ = quadCoupledPayoff 5 := rfl
  have hC2 : ContDiffAt ℝ 2 f₀ (0, 0) := (contDiff_strongBilinearPayoff.of_le le_top).contDiffAt
  rcases quadCoupledPayoff_props 5 with ⟨hv0, _, _, _, hneg⟩; rw [← h5] at hv0 hneg
  have hν : (-1 + 5 * Complex.I : ℂ) ∈
      Dynamics.complexifiedSpectrum (Matrix.toLin' (twoPlayerJacobian f₀ g₀ 0 0)) := by
    rw [twoPlayerJacobian_zeroSum hC2, h5, mem_complexifiedSpectrum_quadCoupledPayoff_iff]
    ring_nf; rw [Complex.I_sq]; norm_num
  have hsqrt : Real.sqrt (1 / 9 : ℝ) = 1 / 3 := by
    rw [show (1 / 9 : ℝ) = (1 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hμ_mom : (2 + 3 * Complex.I : ℂ) ∈ Dynamics.complexifiedSpectrum
      (Matrix.toLin' (acomAdamMomentumBlock f₀ g₀ 1 1 (1 / 9) 0 0)) := by
    rw [mem_complexifiedSpectrum_acomAdamMomentumBlock_iff _ _ one_ne_zero one_ne_zero
      (by norm_num)]
    exact ⟨-1 + 5 * Complex.I, hν, by rw [hsqrt]; push_cast; ring_nf; simp [Complex.I_sq]⟩
  have hμ_A := (mem_complexifiedSpectrum_acomAdamLimitingA f₀ g₀ 1 1 (1 / 2) (1 / 9) 0 0 _).mpr
    (Or.inl hμ_mom)
  refine ⟨corollary_2_2_strictSufficiency hC2 hv0 hneg, hneg, hμ_A, by simp, fun hattr ↦ ?_⟩
  rcases hasFDerivAt_acomAdamMap_at_stationary hC2 hC2.neg hv0 one_ne_zero
      (by norm_num : (0 : ℝ) < 1 / 9) with ⟨L, hFL, hconj⟩
  have hz_mem : (3 + 3 * Complex.I : ℂ) ∈ Dynamics.complexifiedSpectrum
      (fderiv ℝ (acomAdamMap f₀ g₀ 1 1 (1 / 2) (1 / 9) 0 0) (0, 0, 0, 0, 0, 0)).toLinearMap := by
    rw [hFL.fderiv, complexifiedSpectrum_conj_toLin' (adamLinearEquiv 1 1) L.toLinearMap _ hconj,
      toLin'_one_add_smul, Dynamics.mem_complexifiedSpectrum_id_add_smul_iff _ one_ne_zero]
    exact ⟨2 + 3 * Complex.I, hμ_A, by push_cast; ring⟩
  have hre : (3 : ℝ) ≤ ‖(3 + 3 * Complex.I : ℂ)‖ := by
    simpa using Complex.abs_re_le_norm (3 + 3 * Complex.I)
  exact Dynamics.not_isDiscreteAttracting_of_mem_complexifiedSpectrum hz_mem (by linarith)
    hattr.isDiscreteAttracting

/-- Conditional local R-linear convergence of the frozen-increment (`Δx = 0, Δy = 0`) ACOM-ADAM
map `acomAdamMap f (-f) h β₁ β₂ ε 0 0`: under `C^2` stationarity, negative-definite `V'`, `0 < h`,
`0 < β₂ < 2`, `0 < ε`, and the Hurwitz plus step-size assumptions on `acomAdamMomentumBlock`,
`acomAdamMap ... 0 0` converges locally R-linearly to `(xbar, ybar, 0, 0, 0, 0)`. -/
theorem acomAdamMap_frozenZero_local_linear_convergence {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin m)} {ybar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (xbar, ybar))
    (hv0 : twoPlayerVectorField f (fun p ↦ -f p) (xbar, ybar) = 0)
    (hneg : GameTheory.IsQuadNegDef (GameTheory.zeroSumJacobian f xbar ybar))
    {h β₁ β₂ ε : ℝ} (hh : 0 < h) (hβ₂_pos : 0 < β₂) (hβ₂_lt : β₂ < 2) (hε : 0 < ε)
    (hmom_neg : ∀ μ ∈ Dynamics.complexifiedSpectrum
      (Matrix.toLin' (acomAdamMomentumBlock f (fun p ↦ -f p) h β₁ ε xbar ybar)), μ.re < 0)
    (hmom_step : ∀ μ ∈ Dynamics.complexifiedSpectrum
      (Matrix.toLin' (acomAdamMomentumBlock f (fun p ↦ -f p) h β₁ ε xbar ybar)),
      h < (1 / |μ.re|) * (2 / (1 + (μ.im / μ.re) ^ 2))) :
    let F := acomAdamMap f (fun p ↦ -f p) h β₁ β₂ ε 0 0
    GameTheory.IsStrictLocalNashEq f xbar ybar ∧
      (∀ μ ∈ Dynamics.complexifiedSpectrum
        (Matrix.toLin' (acomAdamLimitingA f (fun p ↦ -f p) h β₁ β₂ ε xbar ybar)), μ.re < 0) ∧
      ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ U ⊆ adamDomain m n ε,
        IsOpen U ∧ (xbar, ybar, 0, 0, 0, 0) ∈ U ∧ Set.MapsTo F U U ∧
        (∀ p₀ ∈ U, (fun k ↦ F^[k] p₀ - (xbar, ybar, 0, 0, 0, 0)) =O[Filter.atTop]
          (fun k ↦ r ^ k)) ∧
        (∀ p₀ ∈ U, Filter.Tendsto (fun k ↦ F^[k] p₀) Filter.atTop
          (𝓝 (xbar, ybar, 0, 0, 0, 0))) := by
  intro F; let A := acomAdamLimitingA f (fun p ↦ -f p) h β₁ β₂ ε xbar ybar
  have hA_neg : ∀ μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A), μ.re < 0 := fun μ hμ ↦
    ((mem_complexifiedSpectrum_acomAdamLimitingA _ _ _ _ _ _ _ _ μ).mp hμ).elim (hmom_neg μ)
      fun ⟨_, hμ_eq⟩ ↦ hμ_eq ▸ by simpa using neg_lt_zero.mpr (div_pos hβ₂_pos hh)
  have hA_step : ∀ μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A),
      h < (|μ.re|)⁻¹ * (2 / (1 + (μ.im / μ.re) ^ 2)) := fun μ hμ ↦ by
    rcases (mem_complexifiedSpectrum_acomAdamLimitingA _ _ _ _ _ _ _ _ μ).mp hμ with hmom | ⟨_, rfl⟩
    · simpa only [one_div] using hmom_step μ hmom
    · simp only [Complex.ofReal_re, Complex.ofReal_im, zero_div, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, div_one]
      rw [abs_of_neg (neg_lt_zero.mpr (div_pos hβ₂_pos hh)), neg_neg, inv_div,
        show (h / β₂) * 2 = (2 * h) / β₂ by ring, lt_div_iff₀ hβ₂_pos]; nlinarith
  rcases hasFDerivAt_acomAdamMap_at_stationary hf hf.neg hv0 hh.ne' hε with ⟨L, hFL, hconj⟩
  have hattr_pt : Dynamics.IsDiscreteAttractingPt F (xbar, ybar, 0, 0, 0, 0) := by
    refine ⟨acomAdamMap_isFixedPt_stationary hv0 h β₁ β₂ ε, hFL.differentiableAt, ?_⟩
    rw [Dynamics.isDiscreteAttracting_iff, hFL.fderiv,
      complexifiedSpectrum_conj_toLin' (adamLinearEquiv m n) L.toLinearMap _ hconj,
      toLin'_one_add_smul]
    exact Dynamics.isDiscreteAttracting_iff.mp
      ((Dynamics.isDiscreteAttracting_id_add_smul_iff _ hA_neg hh).mpr hA_step)
  rcases Dynamics.exists_isOpen_tendsto_iterate_of_isDiscreteAttractingPt
      (isOpen_adamDomain m n ε) (stationary_mem_adamDomain xbar ybar hε) hattr_pt with
    ⟨r, hr, U, hU_sub, hU_open, hpU, hmaps, _, hO, htend⟩
  exact ⟨corollary_2_2_strictSufficiency hf hv0 hneg, hA_neg, r, hr, U, hU_sub, hU_open, hpU,
    hmaps, hO, htend⟩

/-- Coupled non-degenerate witness instantiating `acomAdamMap_frozenZero_local_linear_convergence`
on `GameTheory.dampedBilinearPayoff` (`D_{xy}^2 f = 1 ≠ 0`) at `(h, β₁, β₂, ε) = (1/2, 1, 1/2, 16)`.
-/
theorem acomAdamMap_frozenZero_dampedBilinear_witness :
    let f := GameTheory.dampedBilinearPayoff
    let F := acomAdamMap f (fun p ↦ -f p) (1 / 2) 1 (1 / 2) 16 0 0
    GameTheory.hessianXY f 0 0 0 0 = 1 ∧ GameTheory.IsStrictLocalNashEq f 0 0 ∧
      (∀ μ ∈ Dynamics.complexifiedSpectrum
        (Matrix.toLin' (acomAdamLimitingA f (fun p ↦ -f p) (1 / 2) 1 (1 / 2) 16 0 0)),
        μ.re < 0) ∧
      ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ U ⊆ adamDomain 1 1 16,
        IsOpen U ∧ (0, 0, 0, 0, 0, 0) ∈ U ∧ Set.MapsTo F U U ∧
        (∀ p₀ ∈ U, (fun k ↦ F^[k] p₀ - (0, 0, 0, 0, 0, 0)) =O[Filter.atTop] (fun k ↦ r ^ k)) ∧
        (∀ p₀ ∈ U, Filter.Tendsto (fun k ↦ F^[k] p₀) Filter.atTop (𝓝 (0, 0, 0, 0, 0, 0))) := by
  intro f F; let S := Dynamics.complexifiedSpectrum
    (Matrix.toLin' (acomAdamMomentumBlock f (fun p ↦ -f p) (1 / 2) 1 16 0 0))
  have hf1 : f = quadCoupledPayoff 1 := by
    ext p; dsimp only [f]; rw [GameTheory.dampedBilinearPayoff_def, quadCoupledPayoff]; ring
  have hC2 : ContDiffAt ℝ 2 f (0, 0) := hf1 ▸ (contDiff_quadCoupledPayoff 1).contDiffAt.of_le le_top
  rcases quadCoupledPayoff_props 1 with ⟨hv0, _, _, hxy, hneg⟩; rw [← hf1] at hv0 hxy hneg
  have hsqrt16 : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnorm_mu_add_one : ∀ μ ∈ S, ‖μ + 1‖ < 1 := fun μ hμ ↦ by
    rcases (mem_complexifiedSpectrum_acomAdamMomentumBlock_iff _ _
        (by norm_num) one_ne_zero (by norm_num) 0 0 μ).mp hμ with ⟨ν, hν, hquad⟩
    rw [twoPlayerJacobian_zeroSum hC2, hf1, mem_complexifiedSpectrum_quadCoupledPayoff_iff] at hν
    rw [hsqrt16, show (((1 : ℝ) / (1 / 2 : ℝ) : ℝ) : ℂ) = 2 by norm_num,
      show (((1 : ℝ) / ((1 / 2 : ℝ) * 4) : ℝ) : ℂ) = 1 / 2 by norm_num] at hquad
    have hmu_sq : (μ + 1) ^ 2 = 1 + (1 / 2 : ℂ) * ν := by linear_combination hquad
    have hfac : (ν - (-1 + Complex.I)) * (ν - (-1 - Complex.I)) = 0 := by
      linear_combination (by simpa using hν : (ν + 1) ^ 2 + 1 = 0) - Complex.I_sq
    have hnsq : Complex.normSq ((μ + 1) ^ 2) = 1 / 2 := by
      rcases mul_eq_zero.mp hfac with h | h <;> rw [hmu_sq, sub_eq_zero.mp h] <;>
        norm_num [Complex.normSq_apply]
    rw [map_pow, Complex.normSq_eq_norm_sq] at hnsq
    have hsq_lt : ‖μ + 1‖ ^ 2 < 1 := by nlinarith [sq_nonneg (‖μ + 1‖ ^ 2)]
    nlinarith [norm_nonneg (μ + 1)]
  have hmom_neg : ∀ μ ∈ S, μ.re < 0 := fun μ hμ ↦ by
    have hre_le : (μ + 1).re ≤ ‖μ + 1‖ := (le_abs_self _).trans (Complex.abs_re_le_norm (μ + 1))
    simp only [Complex.add_re, Complex.one_re] at hre_le; linarith [hnorm_mu_add_one μ hμ]
  have hst : ∀ μ ∈ S, (1 / 2 : ℝ) < (1 / |μ.re|) * (2 / (1 + (μ.im / μ.re) ^ 2)) := fun μ hμ ↦ by
    have hdisk : ‖1 + ((1 / 2 : ℝ) : ℂ) * μ‖ < 1 := by
      rw [show (1 : ℂ) + ((1 / 2 : ℝ) : ℂ) * μ = ((1 : ℂ) + (μ + 1)) / 2 by push_cast; ring,
        norm_div, Complex.norm_two]
      have htri : ‖(1 : ℂ) + (μ + 1)‖ ≤ 1 + ‖μ + 1‖ := by simpa using norm_add_le (1 : ℂ) (μ + 1)
      linarith [hnorm_mu_add_one μ hμ]
    simpa only [one_div] using (Dynamics.norm_one_add_mul_lt_one_iff (hmom_neg μ hμ)
      (by norm_num : (0 : ℝ) < 1 / 2)).mp hdisk
  rcases acomAdamMap_frozenZero_local_linear_convergence (β₂ := 1 / 2) hC2 hv0 hneg
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmom_neg hst with
    ⟨hnash, hA_neg, hconv⟩
  exact ⟨by rw [hxy]; simp, hnash, hA_neg, hconv⟩

end Papers.arxiv_2304_10317
