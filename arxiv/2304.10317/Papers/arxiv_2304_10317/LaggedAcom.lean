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
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Quadratic Lyapunov Stability & State-Lagged ACOM-RMSProp (`Δx = x_t - x_{t-1}`)

Formalizes the quadratic Lyapunov discrete-time stability criterion and the true state-lagged
fixed-point map for Section 3.1.1 (ACOM-RMSProp) of S. K. Danisetty, S. R. Mylaram, and P. Kumar
(*Adaptive Consensus Optimization Method for GANs*, `arXiv:2304.10317v1`) when the previous iterate
`(x_{t-1}, y_{t-1})` is tracked in the state (`Δx = x - xPrev`, `Δy = y - yPrev`) matching Eqs.
`\eqref{updatex}`–`\eqref{updatey}` and Algorithm 1. For state-lagged ACOM-ADAM,
see `Papers/arxiv_2304_10317/LaggedAdam.lean`.

## Main declarations

- `isDiscreteAttracting_of_quadratic_lyapunov`: quadratic Lyapunov stability criterion over `ℝ`.
- `LaggedRmsIterate`, `laggedRmsDomain`, `isOpen_laggedRmsDomain`, `zero_mem_laggedRmsDomain`,
  `acomLaggedRmsMap`, `acomLaggedRmsMap_isFixedPt_iff`, `laggedRmsLinearEquiv`,
  `acomLaggedRmsStateBlock`, `acomLaggedRmsJacobian`, `hasFDerivAt_acomLaggedRmsMap_at_stationary`,
  `acomLaggedRms_lemma_2_4_counterexample`, `acomLaggedRms_local_convergence_of_lyapunov`,
  `acomLaggedRms_dampedBilinear_witness`.

## Source correspondence

- `paper_arxiv.tex:139-146, 153-240, 428-447`: state-lagged ACOM-RMSProp dynamics, true
  stationary linearization `acomLaggedRmsJacobian`, Lemma 2.4 breakdown counterexample
  (`acomLaggedRms_lemma_2_4_counterexample`), and Lyapunov-based convergence + witness.

## Formalization Notes

- `paper_arxiv.tex:153-240`: analyzing `F` solely on `(x, y, v_x, v_y)` with `Δx = 0, Δy = 0`
  drops the state-dependent ACOM Hessian term `D_{xx}^2 f (x_t - x_{t-1})`. Including
  `(x_{t-1}, y_{t-1})` shifts the stationary Jacobian to `acomLaggedRmsJacobian` (`2 D_{xx}^2 f`
  on `x`, `-D_{xx}^2 f` on `xPrev`) and invalidates the frozen-increment Lemma 2.4 step bound
  (`acomLaggedRms_lemma_2_4_counterexample`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2304_10317

open Matrix Filter Asymptotics GameTheory Dynamics
open scoped Topology Gradient

/-! ### Part 1: Quadratic Lyapunov Discrete-Time Attracting Criterion -/

/-- Discrete quadratic Lyapunov criterion: if `H : Matrix ι ι ℝ` is quadratic positive definite and
`(J *ᵥ u) ⬝ᵥ (H *ᵥ (J *ᵥ u)) < u ⬝ᵥ (H *ᵥ u)` for every nonzero `u : ι → ℝ`, then
`Matrix.toLin' J` is discrete-time attracting (`‖μ‖ < 1` for all `μ ∈ σ_ℂ(toLin' J)`). -/
theorem isDiscreteAttracting_of_quadratic_lyapunov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J H : Matrix ι ι ℝ) (hH : GameTheory.IsQuadPosDef H)
    (hdec : ∀ u : ι → ℝ, u ≠ 0 → (J *ᵥ u) ⬝ᵥ (H *ᵥ (J *ᵥ u)) < u ⬝ᵥ (H *ᵥ u)) :
    Dynamics.IsDiscreteAttracting (Matrix.toLin' J) := by
  rw [Dynamics.isDiscreteAttracting_iff]
  intro μ hμ
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly] at hμ
  have hmap : J.map Complex.ofReal = J.map Complex.ofRealHom := rfl
  have hchar : (J.map Complex.ofReal).charpoly = J.charpoly.map Complex.ofRealHom := by
    rw [hmap, ← Matrix.charpoly_map]
  have hroot : (J.map Complex.ofReal).charpoly.IsRoot μ := by
    rw [Polynomial.IsRoot.def, hchar, Polynomial.eval_map]; exact hμ
  rcases Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot) with ⟨w, hw_ne, hw_eig⟩
  let u : ι → ℝ := fun i ↦ Complex.re (w i)
  let v : ι → ℝ := fun i ↦ Complex.im (w i)
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h; push Not at h
    exact hw_ne (funext fun i ↦ Complex.ext (by simpa [u] using congrFun h.1 i)
      (by simpa [v] using congrFun h.2 i))
  have hJu : J *ᵥ u = μ.re • u - μ.im • v := funext fun i ↦ by
    have hi := congrArg Complex.re (congrFun hw_eig i)
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hi
    simpa [Matrix.mulVec, dotProduct, u, v, sub_eq_add_neg] using hi
  have hJv : J *ᵥ v = μ.im • u + μ.re • v := funext fun i ↦ by
    have hi := congrArg Complex.im (congrFun hw_eig i)
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, Complex.im_sum,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hi
    simpa [Matrix.mulVec, dotProduct, u, v, add_comm] using hi
  have hH_nn : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (H *ᵥ x) := fun x ↦ by
    by_cases hx : x = 0
    · simp [hx]
    · exact ((GameTheory.isQuadPosDef_iff H).mp hH x hx).le
  let E : ℝ := u ⬝ᵥ (H *ᵥ u) + v ⬝ᵥ (H *ᵥ v)
  have hE_pos : 0 < E := by
    rcases huv_ne with hu | hv
    · linarith [(GameTheory.isQuadPosDef_iff H).mp hH u hu, hH_nn v]
    · linarith [hH_nn u, (GameTheory.isQuadPosDef_iff H).mp hH v hv]
  have hJ_lt : (J *ᵥ u) ⬝ᵥ (H *ᵥ (J *ᵥ u)) + (J *ᵥ v) ⬝ᵥ (H *ᵥ (J *ᵥ v)) < E := by
    by_cases hu : u = 0 <;> by_cases hv : v = 0
    · exact False.elim (huv_ne.elim (fun h ↦ h hu) (fun h ↦ h hv))
    · simp only [hu, Matrix.mulVec_zero, dotProduct_zero, zero_add, E]
      exact hdec v hv
    · simp only [hv, Matrix.mulVec_zero, dotProduct_zero, add_zero, E]
      exact hdec u hu
    · linarith [hdec u hu, hdec v hv]
  have hident : (J *ᵥ u) ⬝ᵥ (H *ᵥ (J *ᵥ u)) + (J *ᵥ v) ⬝ᵥ (H *ᵥ (J *ᵥ v)) =
      (μ.re ^ 2 + μ.im ^ 2) * E := by
    rw [hJu, hJv]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add,
      dotProduct_sub, add_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, E]
    ring
  rw [hident] at hJ_lt
  have hnsq_lt : μ.re ^ 2 + μ.im ^ 2 < 1 := by nlinarith
  rw [Complex.norm_def, Real.sqrt_lt' zero_lt_one, Complex.normSq_apply]
  nlinarith

/-! ### Part 2: State-Lagged ACOM-RMSProp Dynamics, Counterexample, & Convergence -/

/-- Six-component state `(x, y, xPrev, yPrev, v_x, v_y)` of state-lagged ACOM-RMSProp. -/
abbrev LaggedRmsIterate (m n : ℕ) :=
  EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
    EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) × (Fin n → ℝ)

/-- Positivity domain `{ q | (∀ i, 0 < v_x i + ε) ∧ (∀ j, 0 < v_y j + ε) }` of `acomLaggedRmsMap`.
-/
def laggedRmsDomain (m n : ℕ) (ε : ℝ) : Set (LaggedRmsIterate m n) :=
  { q | (∀ i : Fin m, 0 < q.2.2.2.2.1 i + ε) ∧ (∀ j : Fin n, 0 < q.2.2.2.2.2 j + ε) }

theorem laggedRmsDomain_def (m n : ℕ) (ε : ℝ) :
    laggedRmsDomain m n ε =
      { q | (∀ i : Fin m, 0 < q.2.2.2.2.1 i + ε) ∧ (∀ j : Fin n, 0 < q.2.2.2.2.2 j + ε) } :=
  by rfl

@[simp] theorem mem_laggedRmsDomain_iff {m n : ℕ} {ε : ℝ} {q : LaggedRmsIterate m n} :
    q ∈ laggedRmsDomain m n ε ↔
      (∀ i : Fin m, 0 < q.2.2.2.2.1 i + ε) ∧ (∀ j : Fin n, 0 < q.2.2.2.2.2 j + ε) := by rfl

/-- `laggedRmsDomain m n ε` is an open subset of `LaggedRmsIterate m n`. -/
theorem isOpen_laggedRmsDomain (m n : ℕ) (ε : ℝ) : IsOpen (laggedRmsDomain m n ε) := by
  rw [show laggedRmsDomain m n ε =
      (⋂ i : Fin m, { q : LaggedRmsIterate m n | 0 < q.2.2.2.2.1 i + ε }) ∩
        (⋂ j : Fin n, { q : LaggedRmsIterate m n | 0 < q.2.2.2.2.2 j + ε }) by ext; simp]
  exact (isOpen_iInter_of_finite fun _ ↦ isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_iInter_of_finite fun _ ↦ isOpen_lt continuous_const (by fun_prop))

private lemma stationary_mem_laggedRmsDomain {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ((x, y, x, y, 0, 0) : LaggedRmsIterate m n) ∈ laggedRmsDomain m n ε :=
  ⟨fun _ ↦ by simpa using hε, fun _ ↦ by simpa using hε⟩

/-- For `0 < ε`, the origin `0 : LaggedRmsIterate m n` lies in `laggedRmsDomain m n ε`. -/
theorem zero_mem_laggedRmsDomain {m n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (0 : LaggedRmsIterate m n) ∈ laggedRmsDomain m n ε :=
  stationary_mem_laggedRmsDomain 0 0 hε

/-- State-lagged ACOM-RMSProp map updating `(x, y, xPrev, yPrev, v_x, v_y)` with state-dependent
increments `Δx = x - xPrev` and `Δy = y - yPrev`. -/
noncomputable def acomLaggedRmsMap {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (h β₁ β₂ ε : ℝ) (q : LaggedRmsIterate m n) : LaggedRmsIterate m n :=
  let Δx := (q.1 - q.2.2.1).ofLp
  let Δy := (q.2.1 - q.2.2.2.1).ofLp
  (WithLp.toLp 2 (fun i ↦ q.1.ofLp i + h * acomGradUpdateX f q.1 q.2.1 Δx i /
      Real.sqrt (q.2.2.2.2.1 i + ε)),
    WithLp.toLp 2 (fun j ↦ q.2.1.ofLp j + h * acomGradUpdateY g q.1 q.2.1 Δy j /
      Real.sqrt (q.2.2.2.2.2 j + ε)),
    q.1,
    q.2.1,
    fun i ↦ (1 - β₁) * q.2.2.2.2.1 i + β₁ * (acomGradUpdateX f q.1 q.2.1 Δx i) ^ 2,
    fun j ↦ (1 - β₂) * q.2.2.2.2.2 j + β₂ * (acomGradUpdateY g q.1 q.2.1 Δy j) ^ 2)

section LaggedRmsSimp
variable {m n : ℕ} (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
  (h β₁ β₂ ε : ℝ) (q : LaggedRmsIterate m n)
theorem acomLaggedRmsMap_def : acomLaggedRmsMap f g h β₁ β₂ ε q =
    (WithLp.toLp 2 (fun i ↦ q.1.ofLp i + h * acomGradUpdateX f q.1 q.2.1 (q.1 - q.2.2.1).ofLp i /
        Real.sqrt (q.2.2.2.2.1 i + ε)),
      WithLp.toLp 2 (fun j ↦ q.2.1.ofLp j +
        h * acomGradUpdateY g q.1 q.2.1 (q.2.1 - q.2.2.2.1).ofLp j / Real.sqrt (q.2.2.2.2.2 j + ε)),
      q.1, q.2.1,
      fun i ↦ (1 - β₁) * q.2.2.2.2.1 i +
        β₁ * (acomGradUpdateX f q.1 q.2.1 (q.1 - q.2.2.1).ofLp i) ^ 2,
      fun j ↦ (1 - β₂) * q.2.2.2.2.2 j +
        β₂ * (acomGradUpdateY g q.1 q.2.1 (q.2.1 - q.2.2.2.1).ofLp j) ^ 2) := by rfl
@[simp] theorem acomLaggedRmsMap_x_ofLp (i : Fin m) :
    (acomLaggedRmsMap f g h β₁ β₂ ε q).1.ofLp i =
      q.1.ofLp i + h * acomGradUpdateX f q.1 q.2.1 (q.1 - q.2.2.1).ofLp i /
        Real.sqrt (q.2.2.2.2.1 i + ε) := by rfl
@[simp] theorem acomLaggedRmsMap_y_ofLp (j : Fin n) :
    (acomLaggedRmsMap f g h β₁ β₂ ε q).2.1.ofLp j =
      q.2.1.ofLp j + h * acomGradUpdateY g q.1 q.2.1 (q.2.1 - q.2.2.2.1).ofLp j /
        Real.sqrt (q.2.2.2.2.2 j + ε) := by rfl
@[simp] theorem acomLaggedRmsMap_xPrev : (acomLaggedRmsMap f g h β₁ β₂ ε q).2.2.1 = q.1 := by rfl
@[simp] theorem acomLaggedRmsMap_yPrev : (acomLaggedRmsMap f g h β₁ β₂ ε q).2.2.2.1 = q.2.1 := by
  rfl
@[simp] theorem acomLaggedRmsMap_vx (i : Fin m) :
    (acomLaggedRmsMap f g h β₁ β₂ ε q).2.2.2.2.1 i =
      (1 - β₁) * q.2.2.2.2.1 i +
        β₁ * (acomGradUpdateX f q.1 q.2.1 (q.1 - q.2.2.1).ofLp i) ^ 2 := by rfl
@[simp] theorem acomLaggedRmsMap_vy (j : Fin n) :
    (acomLaggedRmsMap f g h β₁ β₂ ε q).2.2.2.2.2 j =
      (1 - β₂) * q.2.2.2.2.2 j +
        β₂ * (acomGradUpdateY g q.1 q.2.1 (q.2.1 - q.2.2.2.1).ofLp j) ^ 2 := by rfl
end LaggedRmsSimp

private lemma lagged_vec_eq_zero_iff {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    twoPlayerVectorField f g (x, y) = 0 ↔ gradXVec f x y = 0 ∧ gradYVec g x y = 0 := by
  rw [Prod.ext_iff, twoPlayerVectorField_fst, twoPlayerVectorField_snd, gradXVec_def, gradYVec_def]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨by simp [hx], by simp [hy]⟩,
    fun ⟨hx, hy⟩ ↦ ⟨WithLp.ofLp_injective 2 hx, WithLp.ofLp_injective 2 hy⟩⟩

/-- Fixed-point characterization of `acomLaggedRmsMap` on `laggedRmsDomain m n ε`: when `h ≠ 0`,
`0 < β₁`, and `0 < β₂`, fixed points are precisely diagonal stationary equilibria
`(x, y, x, y, 0, 0)` with `twoPlayerVectorField f g (x, y) = 0`. -/
theorem acomLaggedRmsMap_isFixedPt_iff {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    {h β₁ β₂ ε : ℝ} (hh : h ≠ 0) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    {q : LaggedRmsIterate m n} (hq : q ∈ laggedRmsDomain m n ε) :
    Function.IsFixedPt (acomLaggedRmsMap f g h β₁ β₂ ε) q ↔
      twoPlayerVectorField f g (q.1, q.2.1) = 0 ∧
        q.2.2.1 = q.1 ∧ q.2.2.2.1 = q.2.1 ∧ q.2.2.2.2.1 = 0 ∧ q.2.2.2.2.2 = 0 := by
  rw [mem_laggedRmsDomain_iff] at hq
  refine ⟨fun hfix ↦ ?_, fun ⟨hv0, hxP, hyP, hvx, hvy⟩ ↦ ?_⟩
  · have hxP : q.2.2.1 = q.1 :=
      (congrArg (fun r : LaggedRmsIterate m n ↦ r.2.2.1) hfix).symm
    have hyP : q.2.2.2.1 = q.2.1 :=
      (congrArg (fun r : LaggedRmsIterate m n ↦ r.2.2.2.1) hfix).symm
    have hgx : gradXVec f q.1 q.2.1 = 0 := funext fun i ↦ by
      have hi := congrArg (fun r : LaggedRmsIterate m n ↦ r.1.ofLp i) hfix
      simp only [acomLaggedRmsMap_x_ofLp, hxP, sub_self, WithLp.ofLp_zero, acomGradUpdateX_zero,
        add_eq_left, div_eq_zero_iff, mul_eq_zero] at hi
      exact (hi.resolve_right (Real.sqrt_ne_zero'.mpr (hq.1 i))).resolve_left hh
    have hgy : gradYVec g q.1 q.2.1 = 0 := funext fun j ↦ by
      have hj := congrArg (fun r : LaggedRmsIterate m n ↦ r.2.1.ofLp j) hfix
      simp only [acomLaggedRmsMap_y_ofLp, hyP, sub_self, WithLp.ofLp_zero, acomGradUpdateY_zero,
        add_eq_left, div_eq_zero_iff, mul_eq_zero] at hj
      exact (hj.resolve_right (Real.sqrt_ne_zero'.mpr (hq.2 j))).resolve_left hh
    have hvx : q.2.2.2.2.1 = 0 := funext fun i ↦ by
      have hi := congrArg (fun r : LaggedRmsIterate m n ↦ r.2.2.2.2.1 i) hfix
      simp only [acomLaggedRmsMap_vx, hxP, sub_self, WithLp.ofLp_zero, acomGradUpdateX_zero, hgx,
        Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero] at hi
      simp only [Pi.zero_apply]
      nlinarith
    have hvy : q.2.2.2.2.2 = 0 := funext fun j ↦ by
      have hj := congrArg (fun r : LaggedRmsIterate m n ↦ r.2.2.2.2.2 j) hfix
      simp only [acomLaggedRmsMap_vy, hyP, sub_self, WithLp.ofLp_zero, acomGradUpdateY_zero, hgy,
        Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero] at hj
      simp only [Pi.zero_apply]
      nlinarith
    exact ⟨(lagged_vec_eq_zero_iff f g q.1 q.2.1).mpr ⟨hgx, hgy⟩, hxP, hyP, hvx, hvy⟩
  · rcases (lagged_vec_eq_zero_iff f g q.1 q.2.1).mp hv0 with ⟨hgx, hgy⟩
    have hgx' : ∀ i, gradXVec f q.1 q.2.1 i = 0 := fun i ↦ congrFun hgx i
    have hgy' : ∀ j, gradYVec g q.1 q.2.1 j = 0 := fun j ↦ congrFun hgy j
    rcases q with ⟨x, y, xP, yP, vx, vy⟩
    dsimp only at hxP hyP hvx hvy hgx' hgy'
    subst hxP hyP hvx hvy
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))))
    · ext i; simp only [acomLaggedRmsMap_x_ofLp, sub_self, WithLp.ofLp_zero, acomGradUpdateX_zero,
        hgx', mul_zero, zero_div, add_zero]
    · ext j; simp only [acomLaggedRmsMap_y_ofLp, sub_self, WithLp.ofLp_zero, acomGradUpdateY_zero,
        hgy', mul_zero, zero_div, add_zero]
    · ext i; simp only [acomLaggedRmsMap_vx, sub_self, WithLp.ofLp_zero, acomGradUpdateX_zero, hgx',
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, Pi.zero_apply]
    · ext j; simp only [acomLaggedRmsMap_vy, sub_self, WithLp.ofLp_zero, acomGradUpdateY_zero, hgy',
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, Pi.zero_apply]

/-- Canonical linear equivalence flattening `LaggedRmsIterate m n` onto block coordinates
`((x, y), (xPrev, yPrev), (v_x, v_y))`. -/
def laggedRmsLinearEquiv (m n : ℕ) : LaggedRmsIterate m n ≃ₗ[ℝ]
    ((((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) ⊕ (Fin m ⊕ Fin n)) → ℝ) where
  toFun q := Sum.elim (Sum.elim (Sum.elim q.1.ofLp q.2.1.ofLp)
    (Sum.elim q.2.2.1.ofLp q.2.2.2.1.ofLp)) (Sum.elim q.2.2.2.2.1 q.2.2.2.2.2)
  invFun w := (WithLp.toLp 2 (w ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl),
    WithLp.toLp 2 (w ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr),
    WithLp.toLp 2 (w ∘ Sum.inl ∘ Sum.inr ∘ Sum.inl),
    WithLp.toLp 2 (w ∘ Sum.inl ∘ Sum.inr ∘ Sum.inr),
    w ∘ Sum.inr ∘ Sum.inl, w ∘ Sum.inr ∘ Sum.inr)
  map_add' _ _ := by ext (((_ | _) | (_ | _)) | (_ | _)) <;> rfl
  map_smul' _ _ := by ext (((_ | _) | (_ | _)) | (_ | _)) <;> rfl
  left_inv q := by rcases q with ⟨_, _, _, _, _, _⟩; rfl
  right_inv _ := by ext (((_ | _) | (_ | _)) | (_ | _)) <;> rfl

theorem laggedRmsLinearEquiv_apply {m n : ℕ} (q : LaggedRmsIterate m n) :
    laggedRmsLinearEquiv m n q =
      Sum.elim (Sum.elim (Sum.elim q.1.ofLp q.2.1.ofLp)
        (Sum.elim q.2.2.1.ofLp q.2.2.2.1.ofLp)) (Sum.elim q.2.2.2.2.1 q.2.2.2.2.2) := by rfl

/-- Top-left `((x, y), (xPrev, yPrev))` stationary Jacobian submatrix of `acomLaggedRmsMap`:
`[[I + (h / √ε)(V' + D), -(h / √ε) D], [I, 0]]`, where `D = diag(D_{xx}^2 f, D_{yy}^2 g)`. -/
noncomputable def acomLaggedRmsStateBlock {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (h ε : ℝ) (xbar : EuclideanSpace ℝ (Fin m)) (ybar : EuclideanSpace ℝ (Fin n)) :
    Matrix ((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) ((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) ℝ :=
  let D :=
    Matrix.fromBlocks (GameTheory.hessianXX f xbar ybar) 0 0 (GameTheory.hessianYY g xbar ybar)
  Matrix.fromBlocks (1 + (h / Real.sqrt ε) • (twoPlayerJacobian f g xbar ybar + D))
    ((-(h / Real.sqrt ε)) • D) 1 0

theorem acomLaggedRmsStateBlock_def {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (h ε : ℝ) (xbar : EuclideanSpace ℝ (Fin m)) (ybar : EuclideanSpace ℝ (Fin n)) :
    acomLaggedRmsStateBlock f g h ε xbar ybar =
      let D :=
        Matrix.fromBlocks (GameTheory.hessianXX f xbar ybar) 0 0 (GameTheory.hessianYY g xbar ybar)
      Matrix.fromBlocks (1 + (h / Real.sqrt ε) • (twoPlayerJacobian f g xbar ybar + D))
        ((-(h / Real.sqrt ε)) • D) 1 0 := by rfl

/-- Full stationary Jacobian of `acomLaggedRmsMap` at `(xbar, ybar, xbar, ybar, 0, 0)`. -/
noncomputable def acomLaggedRmsJacobian {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (h β₁ β₂ ε : ℝ) (xbar : EuclideanSpace ℝ (Fin m)) (ybar : EuclideanSpace ℝ (Fin n)) :
    Matrix (((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) ⊕ (Fin m ⊕ Fin n))
      (((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) ⊕ (Fin m ⊕ Fin n)) ℝ :=
  Matrix.fromBlocks (acomLaggedRmsStateBlock f g h ε xbar ybar) 0 0
    (Matrix.fromBlocks ((1 - β₁) • 1) 0 0 ((1 - β₂) • 1))

theorem acomLaggedRmsJacobian_def {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (h β₁ β₂ ε : ℝ) (xbar : EuclideanSpace ℝ (Fin m)) (ybar : EuclideanSpace ℝ (Fin n)) :
    acomLaggedRmsJacobian f g h β₁ β₂ ε xbar ybar =
      Matrix.fromBlocks (acomLaggedRmsStateBlock f g h ε xbar ybar) 0 0
        (Matrix.fromBlocks ((1 - β₁) • 1) 0 0 ((1 - β₂) • 1)) := by rfl

/-- Exact `C^2` stationary Fréchet linearization of `acomLaggedRmsMap` at
`(xbar, ybar, xbar, ybar, 0, 0)`, proving the Jacobian equals `acomLaggedRmsJacobian`. -/
theorem hasFDerivAt_acomLaggedRmsMap_at_stationary {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin m)} {ybar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (xbar, ybar)) (hg : ContDiffAt ℝ 2 g (xbar, ybar))
    (hv0 : twoPlayerVectorField f g (xbar, ybar) = 0)
    (h β₁ β₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : LaggedRmsIterate m n →L[ℝ] LaggedRmsIterate m n,
      HasFDerivAt (acomLaggedRmsMap f g h β₁ β₂ ε) L (xbar, ybar, xbar, ybar, 0, 0) ∧
      (laggedRmsLinearEquiv m n).conj L.toLinearMap =
        Matrix.toLin' (acomLaggedRmsJacobian f g h β₁ β₂ ε xbar ybar) := by
  let q₀ : LaggedRmsIterate m n := (xbar, ybar, xbar, ybar, 0, 0)
  rcases (lagged_vec_eq_zero_iff f g xbar ybar).mp hv0 with ⟨hgx0, hgy0⟩
  let e := (laggedRmsLinearEquiv m n).toContinuousLinearEquiv
  let M := acomLaggedRmsJacobian f g h β₁ β₂ ε xbar ybar
  let Mclm := (Matrix.toLin' M).toContinuousLinearMap
  let L := e.symm.toContinuousLinearMap.comp (Mclm.comp e.toContinuousLinearMap)
  let cCoord := fun idx ↦ (ContinuousLinearMap.proj idx).comp e.toContinuousLinearMap
  let pXY : LaggedRmsIterate m n →L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let pXYX : LaggedRmsIterate m n →L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
        ((ContinuousLinearMap.fst ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
  let pXYY : LaggedRmsIterate m n →L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
        ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))))
  have hsq_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hquot : ∀ {u : LaggedRmsIterate m n → ℝ} {du : LaggedRmsIterate m n →L[ℝ] ℝ} (idxV),
      u q₀ = 0 → cCoord idxV q₀ = 0 → HasFDerivAt u du q₀ → HasFDerivAt (fun r ↦ h * u r /
        Real.sqrt (cCoord idxV r + ε)) ((h / Real.sqrt ε) • du) q₀ := fun idxV hu0 hv0' hdu ↦
    ((((hdu.const_mul h).mul (((((cCoord idxV).differentiableAt.add_const ε).sqrt (by simp [hv0',
      hε.ne'])).inv (by simp [hv0', hsq_ne])).hasFDerivAt))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm))
      |>.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp [hu0, hv0']; ring))
  have hmom : ∀ (β : ℝ) {u : LaggedRmsIterate m n → ℝ} {du : LaggedRmsIterate m n →L[ℝ] ℝ} (idxV),
      u q₀ = 0 → HasFDerivAt u du q₀ →
      HasFDerivAt (fun r ↦ (1 - β) * cCoord idxV r + β * (u r) ^ 2) ((1 - β) • cCoord idxV) q₀ :=
    fun β u du idxV u0 hdu ↦
      ((((cCoord idxV).hasFDerivAt.const_mul (1 - β)).add ((hdu.pow 2).const_mul β)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [u0]))
  have he : ∀ r, e r = laggedRmsLinearEquiv m n r := fun _ ↦ rfl
  have hc : ∀ idx r, cCoord idx r = laggedRmsLinearEquiv m n r idx := fun _ _ ↦ rfl
  have hdx : ∀ i : Fin m, ∃ dux : LaggedRmsIterate m n →L[ℝ] ℝ,
      HasFDerivAt (fun r : LaggedRmsIterate m n ↦
        acomGradUpdateX f r.1 r.2.1 (r.1 - r.2.2.1).ofLp i) dux q₀ ∧
        ∀ w : LaggedRmsIterate m n, dux w =
          2 * (GameTheory.hessianXX f xbar ybar *ᵥ w.1.ofLp) i +
            (GameTheory.hessianXY f xbar ybar *ᵥ w.2.1.ofLp) i -
            (GameTheory.hessianXX f xbar ybar *ᵥ w.2.2.1.ofLp) i := fun i ↦ by
    have hgrad := (hasFDerivAt_gradXVec hf i).comp q₀ pXY.hasFDerivAt
    have hhess := (hasFDerivAt_hessianXX_sub_mulVec_at_diag hf i).comp q₀ pXYX.hasFDerivAt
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
  have hdy : ∀ j : Fin n, ∃ duy : LaggedRmsIterate m n →L[ℝ] ℝ,
      HasFDerivAt (fun r : LaggedRmsIterate m n ↦
        acomGradUpdateY g r.1 r.2.1 (r.2.1 - r.2.2.2.1).ofLp j) duy q₀ ∧
        ∀ w : LaggedRmsIterate m n, duy w =
          (hessianYX g xbar ybar *ᵥ w.1.ofLp) j +
            2 * (GameTheory.hessianYY g xbar ybar *ᵥ w.2.1.ofLp) j -
            (GameTheory.hessianYY g xbar ybar *ᵥ w.2.2.2.1.ofLp) j := fun j ↦ by
    have hgrad := (hasFDerivAt_gradYVec hg j).comp q₀ pXY.hasFDerivAt
    have hhess := (hasFDerivAt_hessianYY_sub_mulVec_at_diag hg j).comp q₀ pXYY.hasFDerivAt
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
  have hcoord : ∀ idx {u : LaggedRmsIterate m n → ℝ} {u' : LaggedRmsIterate m n →L[ℝ] ℝ},
      HasFDerivAt u u' q₀ → (∀ r, e (acomLaggedRmsMap f g h β₁ β₂ ε r) idx = u r) →
      (∀ w, u' w = (M *ᵥ laggedRmsLinearEquiv m n w) idx) →
      HasFDerivAt (fun r ↦ e (acomLaggedRmsMap f g h β₁ β₂ ε r) idx)
        ((ContinuousLinearMap.proj idx).comp (Mclm.comp e.toContinuousLinearMap)) q₀ :=
    fun _ _ _ hu heq hlin ↦
      (hu.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)).congr_fderiv
        (ContinuousLinearMap.ext hlin)
  have hpi : HasFDerivAt (fun r ↦ e (acomLaggedRmsMap f g h β₁ β₂ ε r))
      (Mclm.comp e.toContinuousLinearMap) q₀ := by
    rw [show Mclm.comp e.toContinuousLinearMap = ContinuousLinearMap.pi fun idx ↦
        (ContinuousLinearMap.proj idx).comp (Mclm.comp e.toContinuousLinearMap) from
      ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ rfl]
    refine hasFDerivAt_pi.mpr fun idx ↦ ?_
    rcases idx with ((i | j) | (i | j)) | (i | j)
    · rcases hdx i with ⟨dux, hdux, hdux_eval⟩
      have hu0 : acomGradUpdateX f q₀.1 q₀.2.1 (q₀.1 - q₀.2.2.1).ofLp i = 0 := by
        dsimp only [q₀]; rw [sub_self, WithLp.ofLp_zero, acomGradUpdateX_zero, hgx0]; rfl
      refine hcoord _ ((cCoord (Sum.inl (Sum.inl (Sum.inl i)))).hasFDerivAt.add
        (hquot (Sum.inr (Sum.inl i)) hu0 rfl hdux))
        (fun _ ↦ by simp [he, hc, laggedRmsLinearEquiv_apply]) fun w ↦ ?_
      rw [add_apply, smul_apply, smul_eq_mul, hdux_eval w]
      simp only [hc, M, acomLaggedRmsJacobian_def, acomLaggedRmsStateBlock_def,
        twoPlayerJacobian_def, laggedRmsLinearEquiv_apply, Matrix.fromBlocks_mulVec,
        Matrix.zero_mulVec, add_zero, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    · rcases hdy j with ⟨duy, hduy, hduy_eval⟩
      have hu0 : acomGradUpdateY g q₀.1 q₀.2.1 (q₀.2.1 - q₀.2.2.2.1).ofLp j = 0 := by
        dsimp only [q₀]; rw [sub_self, WithLp.ofLp_zero, acomGradUpdateY_zero, hgy0]; rfl
      refine hcoord _ ((cCoord (Sum.inl (Sum.inl (Sum.inr j)))).hasFDerivAt.add
        (hquot (Sum.inr (Sum.inr j)) hu0 rfl hduy))
        (fun _ ↦ by simp [he, hc, laggedRmsLinearEquiv_apply]) fun w ↦ ?_
      rw [add_apply, smul_apply, smul_eq_mul, hduy_eval w]
      simp only [hc, M, acomLaggedRmsJacobian_def, acomLaggedRmsStateBlock_def,
        twoPlayerJacobian_def, laggedRmsLinearEquiv_apply, Matrix.fromBlocks_mulVec,
        Matrix.zero_mulVec, add_zero, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    · refine hcoord _ (cCoord (Sum.inl (Sum.inl (Sum.inl i)))).hasFDerivAt
        (fun _ ↦ by simp [he, hc, laggedRmsLinearEquiv_apply]) fun w ↦ by
          simp only [hc, M, acomLaggedRmsJacobian_def, acomLaggedRmsStateBlock_def,
            laggedRmsLinearEquiv_apply, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
            Matrix.one_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inr,
            add_zero]
    · refine hcoord _ (cCoord (Sum.inl (Sum.inl (Sum.inr j)))).hasFDerivAt
        (fun _ ↦ by simp [he, hc, laggedRmsLinearEquiv_apply]) fun w ↦ by
          simp only [hc, M, acomLaggedRmsJacobian_def, acomLaggedRmsStateBlock_def,
            laggedRmsLinearEquiv_apply, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
            Matrix.one_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inr,
            add_zero]
    · rcases hdx i with ⟨dux, hdux, _⟩
      have hu0 : acomGradUpdateX f q₀.1 q₀.2.1 (q₀.1 - q₀.2.2.1).ofLp i = 0 := by
        dsimp only [q₀]; rw [sub_self, WithLp.ofLp_zero, acomGradUpdateX_zero, hgx0]; rfl
      refine hcoord _ (hmom β₁ (Sum.inr (Sum.inl i)) hu0 hdux)
        (fun _ ↦ by simp [he, hc, laggedRmsLinearEquiv_apply]) fun w ↦ by
          simp only [smul_apply, smul_eq_mul, hc, M, acomLaggedRmsJacobian_def,
            laggedRmsLinearEquiv_apply, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
            Matrix.smul_mulVec, Matrix.one_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
            Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, zero_add, add_zero]
    · rcases hdy j with ⟨duy, hduy, _⟩
      have hu0 : acomGradUpdateY g q₀.1 q₀.2.1 (q₀.2.1 - q₀.2.2.2.1).ofLp j = 0 := by
        dsimp only [q₀]; rw [sub_self, WithLp.ofLp_zero, acomGradUpdateY_zero, hgy0]; rfl
      refine hcoord _ (hmom β₂ (Sum.inr (Sum.inr j)) hu0 hduy)
        (fun _ ↦ by simp [he, hc, laggedRmsLinearEquiv_apply]) fun w ↦ by
          simp only [smul_apply, smul_eq_mul, hc, M, acomLaggedRmsJacobian_def,
            laggedRmsLinearEquiv_apply, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
            Matrix.smul_mulVec, Matrix.one_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
            Sum.elim_inr, Pi.smul_apply, zero_add]
  refine ⟨L, (e.symm.toContinuousLinearMap.hasFDerivAt.comp q₀ hpi).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ (e.symm_apply_apply _).symm), LinearMap.ext fun w ↦ ?_⟩
  rw [LinearEquiv.conj_apply]
  change laggedRmsLinearEquiv m n ((laggedRmsLinearEquiv m n).symm (Mclm
    (laggedRmsLinearEquiv m n ((laggedRmsLinearEquiv m n).symm w)))) = Matrix.toLin' M w
  simp only [LinearEquiv.apply_symm_apply]; rfl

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

/-- State-lagged Hurwitz-to-Schur step-size breakdown counterexample: for
`f(x, y) = -(1/2) x₀² + (1/2) y₀²` (`g = -f`) and `(h, β₁, β₂, ε) = (1, 1/2, 1/2, 1)`,
`V'(0, 0) = -I` is quadratic negative definite and `h / √ε = 1 < 2` satisfies the
frozen-increment step-size bound, yet the state-lagged map `acomLaggedRmsMap` has complexified
eigenvalue `(-1 - √5)/2 < -1` (`‖(-1 - √5)/2‖ > 1`) and is not discretely attracting at
`(0, 0, 0, 0, 0, 0)`. -/
theorem acomLaggedRms_lemma_2_4_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun p ↦ -(1 / 2 : ℝ) * (p.1.ofLp 0) ^ 2 + (1 / 2 : ℝ) * (p.2.ofLp 0) ^ 2
    let g : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ -f p
    let F := acomLaggedRmsMap f g 1 (1 / 2) (1 / 2) 1
    let lam : ℝ := (-1 - Real.sqrt 5) / 2
    ContDiff ℝ ⊤ f ∧ twoPlayerVectorField f g (0, 0) = 0 ∧
      GameTheory.IsQuadNegDef (GameTheory.zeroSumJacobian f 0 0) ∧
      (∀ ν ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' (GameTheory.zeroSumJacobian f 0 0)),
        (1 : ℝ) / Real.sqrt 1 < (1 / |ν.re|) * (2 / (1 + (ν.im / ν.re) ^ 2))) ∧
      (lam : ℂ) ∈ Dynamics.complexifiedSpectrum (fderiv ℝ F (0, 0, 0, 0, 0, 0)).toLinearMap ∧
      1 < ‖(lam : ℂ)‖ ∧ ¬ Dynamics.IsDiscreteAttractingPt F (0, 0, 0, 0, 0, 0) := by
  intro f g F lam
  let e₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let L₁ :=
    e₀.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
  let L₂ :=
    e₀.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
  let H := (-L₁).smulRight L₁ + L₂.smulRight L₂
  have hf_eq : f = fun p ↦ -(1 / 2 : ℝ) * (L₁ p) ^ 2 + (1 / 2 : ℝ) * (L₂ p) ^ 2 := by
    ext p; simp [f, L₁, L₂, e₀]
  have hCinf : ContDiff ℝ ⊤ f := by rw [hf_eq]; fun_prop
  have hC2 : ContDiffAt ℝ 2 f (0, 0) := (hCinf.of_le le_top).contDiffAt
  have hfd2 : fderiv ℝ (fderiv ℝ f) (0, 0) = H := by
    rw [show fderiv ℝ f = H from funext fun p ↦ (by
      rw [hf_eq]
      exact ((((L₁.hasFDerivAt (x := p)).pow 2).const_mul (-(1 / 2 : ℝ))).add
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
  have hxy : GameTheory.hessianXY f 0 0 = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [GameTheory.hessianXY_apply, hfd2, H, L₁, L₂, e₀]
  have hv0 : twoPlayerVectorField f g (0, 0) = 0 := by
    have hfx0 : fderiv ℝ (fun x' ↦ f (x', (0 : EuclideanSpace ℝ (Fin 1)))) 0 = 0 :=
      ((((e₀.hasFDerivAt (x := 0)).pow 2).const_mul (-(1 / 2 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp [f, e₀])).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [e₀]) |>.fderiv
    have hfy0 : fderiv ℝ (fun y' ↦ f ((0 : EuclideanSpace ℝ (Fin 1)), y')) 0 = 0 :=
      ((((e₀.hasFDerivAt (x := 0)).pow 2).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp [f, e₀])).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [e₀]) |>.fderiv
    rw [twoPlayerVectorField_zeroSum]
    exact Prod.ext (by simp [GameTheory.zeroSumVectorField_fst, gradient, hfx0])
      (by simp [GameTheory.zeroSumVectorField_snd, gradient, hfy0])
  have hJ : GameTheory.zeroSumJacobian f 0 0 = -1 := by
    rw [GameTheory.zeroSumJacobian_def, hxx, hxy, hyy]
    ext (i | j) (k | l) <;> simp [Matrix.one_apply]
  have hpos1 : GameTheory.IsQuadPosDef (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    (GameTheory.isQuadPosDef_iff 1).mpr fun w hw ↦ by
      simp only [dotProduct, Matrix.one_mulVec, Fin.sum_univ_one]
      exact mul_self_pos.mpr fun h0 ↦ hw (funext fun j ↦ Subsingleton.elim j 0 ▸ h0)
  have hneg : GameTheory.IsQuadNegDef (GameTheory.zeroSumJacobian f 0 0) :=
    (GameTheory.isQuadNegDef_zeroSumJacobian_iff f 0 0).mpr
      ⟨hxx ▸ (GameTheory.isQuadNegDef_neg_iff 1).mpr hpos1, hyy ▸ hpos1⟩
  have hstep : ∀ ν ∈ Dynamics.complexifiedSpectrum
      (Matrix.toLin' (GameTheory.zeroSumJacobian f 0 0)),
      (1 : ℝ) / Real.sqrt 1 < (1 / |ν.re|) * (2 / (1 + (ν.im / ν.re) ^ 2)) := fun ν hν ↦ by
    rw [hJ, show (-1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) = (-1 : ℝ) • 1 by simp,
      mem_complexifiedSpectrum_smul_one_iff] at hν
    rcases hν with ⟨_, rfl⟩; norm_num
  rcases hasFDerivAt_acomLaggedRmsMap_at_stationary hC2 hC2.neg hv0 1 (1 / 2) (1 / 2) zero_lt_one
    with ⟨L, hFL, hconj⟩
  let u : (((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ⊕ (Fin 1 ⊕ Fin 1)) → ℝ := fun idx ↦ match idx with
    | Sum.inl (Sum.inl (Sum.inl _)) => lam
    | Sum.inl (Sum.inr (Sum.inl _)) => 1
    | _ => 0
  have hu_ne : u ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 (Sum.inl (Sum.inr (Sum.inl 0))))
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hquad : lam ^ 2 + lam - 1 = 0 := by dsimp only [lam]; nlinarith [hsq5]
  have hyx_neg : hessianYX g 0 0 = 0 := by
    rw [hessianYX_neg hC2, hessianYX_eq_transpose_hessianXY hC2, hxy]; simp
  have hyy_neg : GameTheory.hessianYY g 0 0 = -1 := by
    rw [hessianYY_neg hC2, hyy]
  have hu_eig : acomLaggedRmsJacobian f g 1 (1 / 2) (1 / 2) 1 0 0 *ᵥ u = lam • u := by
    ext idx
    rw [acomLaggedRmsJacobian_def, acomLaggedRmsStateBlock_def, twoPlayerJacobian_def,
      hxx, hxy, hyx_neg, hyy_neg]
    rcases idx with ((i | j) | (i | j)) | (i | j)
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp only [Real.sqrt_one, div_one, Matrix.fromBlocks_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
        Sum.elim_inl, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, add_zero,
        Function.comp_apply, u]
      linear_combination -hquad
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      simp [Matrix.fromBlocks_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec,
        Matrix.zero_mulVec, Function.comp_apply, u]
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp [Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, Function.comp_apply, u]
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      simp [Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, Function.comp_apply, u]
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp [Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
        Function.comp_apply, u]
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      simp [Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
        Function.comp_apply, u]
  have hlam_mem : (lam : ℂ) ∈
      Dynamics.complexifiedSpectrum (fderiv ℝ F (0, 0, 0, 0, 0, 0)).toLinearMap := by
    rw [hFL.fderiv, complexifiedSpectrum_conj_toLin' (laggedRmsLinearEquiv 1 1) L.toLinearMap _
      hconj]
    exact (Dynamics.real_mem_complexifiedSpectrum_toLin'_iff_exists_mulVec _ lam).mpr
      ⟨u, hu_ne, hu_eig⟩
  have hgt2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hnorm_gt : 1 < ‖(lam : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by dsimp only [lam]; linarith)]
    dsimp only [lam]; linarith
  exact ⟨hCinf, hv0, hneg, hstep, hlam_mem, hnorm_gt, fun hattr ↦
    Dynamics.not_isDiscreteAttracting_of_mem_complexifiedSpectrum hlam_mem hnorm_gt.le
      hattr.isDiscreteAttracting⟩

/-- Repaired local R-linear convergence of state-lagged ACOM-RMSProp: if `(xbar, ybar)` is a `C^2`
stationary point, `h ≠ 0`, `0 < β₁, β₂ < 2`, `0 < ε`, and `H` is a quadratic positive
definite Lyapunov matrix strictly decreasing along `acomLaggedRmsStateBlock`, then
`acomLaggedRmsMap` is locally R-linearly convergent on an invariant open neighborhood
`U ⊆ laggedRmsDomain m n ε`. -/
theorem acomLaggedRms_local_convergence_of_lyapunov {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin m)} {ybar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (xbar, ybar)) (hg : ContDiffAt ℝ 2 g (xbar, ybar))
    (hv0 : twoPlayerVectorField f g (xbar, ybar) = 0)
    {h β₁ β₂ ε : ℝ} (hh : h ≠ 0) (hβ₁_pos : 0 < β₁) (hβ₁_lt : β₁ < 2)
    (hβ₂_pos : 0 < β₂) (hβ₂_lt : β₂ < 2) (hε : 0 < ε)
    (H : Matrix ((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) ((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) ℝ)
    (hH : GameTheory.IsQuadPosDef H)
    (hdec : ∀ u : ((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) → ℝ, u ≠ 0 →
      (acomLaggedRmsStateBlock f g h ε xbar ybar *ᵥ u) ⬝ᵥ
        (H *ᵥ (acomLaggedRmsStateBlock f g h ε xbar ybar *ᵥ u)) < u ⬝ᵥ (H *ᵥ u)) :
    let F := acomLaggedRmsMap f g h β₁ β₂ ε
    let qbar : LaggedRmsIterate m n := (xbar, ybar, xbar, ybar, 0, 0)
    Dynamics.IsDiscreteAttractingPt F qbar ∧
      ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ U ⊆ laggedRmsDomain m n ε,
        IsOpen U ∧ qbar ∈ U ∧ Set.MapsTo F U U ∧
        (∀ p₀ ∈ U, (fun k ↦ F^[k] p₀ - qbar) =O[Filter.atTop] (fun k ↦ r ^ k)) ∧
        (∀ p₀ ∈ U, Filter.Tendsto (fun k ↦ F^[k] p₀) Filter.atTop (𝓝 qbar)) := by
  intro F qbar
  have hq_dom : qbar ∈ laggedRmsDomain m n ε := stationary_mem_laggedRmsDomain xbar ybar hε
  rcases hasFDerivAt_acomLaggedRmsMap_at_stationary hf hg hv0 h β₁ β₂ hε with ⟨L, hFL, hconj⟩
  have hstate := isDiscreteAttracting_of_quadratic_lyapunov
    (acomLaggedRmsStateBlock f g h ε xbar ybar) H hH hdec
  have hmom : Dynamics.IsDiscreteAttracting (Matrix.toLin' (Matrix.fromBlocks
      ((1 - β₁) • (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0
      ((1 - β₂) • (1 : Matrix (Fin n) (Fin n) ℝ)))) := by
    rw [Dynamics.isDiscreteAttracting_iff]
    intro μ hμ
    rw [mem_complexifiedSpectrum_fromBlocks_zero, mem_complexifiedSpectrum_smul_one_iff,
      mem_complexifiedSpectrum_smul_one_iff] at hμ
    rcases hμ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_lt] <;> constructor <;> linarith
  have hattr_J : Dynamics.IsDiscreteAttracting
      (Matrix.toLin' (acomLaggedRmsJacobian f g h β₁ β₂ ε xbar ybar)) :=
    (Dynamics.isDiscreteAttracting_toLin'_fromBlocks_zero₁₂_iff _ _ _).mpr ⟨hstate, hmom⟩
  have hattr_L : Dynamics.IsDiscreteAttracting L.toLinearMap := by
    rw [Dynamics.isDiscreteAttracting_iff,
      complexifiedSpectrum_conj_toLin' (laggedRmsLinearEquiv m n) L.toLinearMap _ hconj]
    exact hattr_J
  have hattr_pt : Dynamics.IsDiscreteAttractingPt F qbar :=
    ⟨(acomLaggedRmsMap_isFixedPt_iff f g hh hβ₁_pos hβ₂_pos hq_dom).mpr
      ⟨hv0, rfl, rfl, rfl, rfl⟩, hFL.differentiableAt, by rwa [hFL.fderiv]⟩
  rcases Dynamics.exists_isOpen_tendsto_iterate_of_isDiscreteAttractingPt
      (isOpen_laggedRmsDomain m n ε) hq_dom hattr_pt with
    ⟨r, hr, U, hU_sub, hU_open, hqU, hmaps, _, hO, htend⟩
  exact ⟨hattr_pt, r, hr, U, hU_sub, hU_open, hqU, hmaps, hO, htend⟩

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

/-- Coupled non-degenerate state-lagged ACOM-RMSProp convergence witness on
`GameTheory.dampedBilinearPayoff` (`hessianXY = 1 ≠ 0`) with `(h, β₁, β₂, ε) = (1/4, 1/2, 1/2, 1)`.
-/
theorem acomLaggedRms_dampedBilinear_witness :
    let f := GameTheory.dampedBilinearPayoff
    let F := acomLaggedRmsMap f (fun p ↦ -f p) (1 / 4) (1 / 2) (1 / 2) 1
    GameTheory.hessianXY f 0 0 ≠ 0 ∧ GameTheory.IsStrictLocalNashEq f 0 0 ∧
      Dynamics.IsDiscreteAttractingPt F (0, 0, 0, 0, 0, 0) ∧
      ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ U ⊆ laggedRmsDomain 1 1 1,
        IsOpen U ∧ ((0, 0, 0, 0, 0, 0) : LaggedRmsIterate 1 1) ∈ U ∧ Set.MapsTo F U U ∧
        (∀ p₀ ∈ U, (fun k ↦ F^[k] p₀ - (0, 0, 0, 0, 0, 0)) =O[Filter.atTop] (fun k ↦ r ^ k)) ∧
        (∀ p₀ ∈ U, Filter.Tendsto (fun k ↦ F^[k] p₀) Filter.atTop (𝓝 (0, 0, 0, 0, 0, 0))) := by
  intro f F
  rcases GameTheory.isStrictLocalNashEq_dampedBilinearPayoff with ⟨hnash, _, _⟩
  rcases dampedBilinear_zeroSum_derivs with ⟨hCinf, hv0, hxx, hyy, hxy, hyx⟩
  have hxy_ne : GameTheory.hessianXY f 0 0 ≠ 0 := fun h0 ↦
    one_ne_zero (by have h1 := congrFun (congrFun hxy 0) 0; rw [h0] at h1; exact h1.symm)
  have hC2 : ContDiffAt ℝ 2 f (0, 0) := (hCinf.of_le le_top).contDiffAt
  let H : Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
    Matrix.diagonal (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 / 4 : ℝ)))
  have hH : GameTheory.IsQuadPosDef H := (GameTheory.isQuadPosDef_iff H).mpr fun u hu ↦ by
    have hsum : u ⬝ᵥ (H *ᵥ u) =
        u (Sum.inl (Sum.inl 0)) ^ 2 + u (Sum.inl (Sum.inr 0)) ^ 2 +
          (1 / 4 : ℝ) * (u (Sum.inr (Sum.inl 0)) ^ 2 + u (Sum.inr (Sum.inr 0)) ^ 2) := by
      simp only [H, Matrix.mulVec_diagonal, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
        Sum.elim_inl, Sum.elim_inr]; ring
    rw [hsum]
    by_contra hle; push Not at hle
    have hx0 : u (Sum.inl (Sum.inl 0)) = 0 := by nlinarith [sq_nonneg (u (Sum.inl (Sum.inr 0)))]
    have hy0 : u (Sum.inl (Sum.inr 0)) = 0 := by nlinarith [sq_nonneg (u (Sum.inl (Sum.inl 0)))]
    have hpx0 : u (Sum.inr (Sum.inl 0)) = 0 := by nlinarith [sq_nonneg (u (Sum.inr (Sum.inr 0)))]
    have hpy0 : u (Sum.inr (Sum.inr 0)) = 0 := by nlinarith [sq_nonneg (u (Sum.inr (Sum.inl 0)))]
    exact hu (funext fun r ↦ by
      rcases r with (i | j) | (i | j) <;> simp only [Fin.eq_zero]
      · exact hx0
      · exact hy0
      · exact hpx0
      · exact hpy0)
  have hdec : ∀ u : ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) → ℝ, u ≠ 0 →
      (acomLaggedRmsStateBlock f (fun p ↦ -f p) (1 / 4) 1 0 0 *ᵥ u) ⬝ᵥ
        (H *ᵥ (acomLaggedRmsStateBlock f (fun p ↦ -f p) (1 / 4) 1 0 0 *ᵥ u)) <
        u ⬝ᵥ (H *ᵥ u) := fun u hu ↦ by
    set x := u (Sum.inl (Sum.inl 0))
    set y := u (Sum.inl (Sum.inr 0))
    set px := u (Sum.inr (Sum.inl 0))
    set py := u (Sum.inr (Sum.inr 0))
    have hxy_neg : GameTheory.hessianXY (fun p ↦ -f p) 0 0 = -1 := by
      rw [hessianXY_neg hC2, hxy]
    have hyx_neg : hessianYX (fun p ↦ -f p) 0 0 = -1 := by
      rw [hessianYX_neg hC2, hyx]
    have hyy_neg : GameTheory.hessianYY (fun p ↦ -f p) 0 0 = -1 := by
      rw [hessianYY_neg hC2, hyy]
    have hstate_mul : ∀ w : (Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1) → ℝ,
        w ⬝ᵥ (H *ᵥ w) = w (Sum.inl (Sum.inl 0)) ^ 2 + w (Sum.inl (Sum.inr 0)) ^ 2 +
          (1 / 4 : ℝ) * (w (Sum.inr (Sum.inl 0)) ^ 2 + w (Sum.inr (Sum.inr 0)) ^ 2) := fun w ↦ by
      simp only [H, Matrix.mulVec_diagonal, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
        Sum.elim_inl, Sum.elim_inr]; ring
    have hdiff : u ⬝ᵥ (H *ᵥ u) -
        (acomLaggedRmsStateBlock f (fun p ↦ -f p) (1 / 4) 1 0 0 *ᵥ u) ⬝ᵥ
          (H *ᵥ (acomLaggedRmsStateBlock f (fun p ↦ -f p) (1 / 4) 1 0 0 *ᵥ u)) =
        (3 / 16 : ℝ) * (px - (2 / 3 : ℝ) * x - (1 / 3 : ℝ) * y) ^ 2 +
          (3 / 16 : ℝ) * (py + (1 / 3 : ℝ) * x - (2 / 3 : ℝ) * y) ^ 2 +
          (1 / 3 : ℝ) * (x ^ 2 + y ^ 2) := by
      dsimp only [f] at hxx hxy hyx_neg hyy_neg ⊢
      rw [hstate_mul u, hstate_mul _]
      simp only [acomLaggedRmsStateBlock_def, twoPlayerJacobian_def, hxx, hxy, hyx_neg, hyy_neg,
        Real.sqrt_one, div_one, Matrix.fromBlocks_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_inl, Sum.elim_inr,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.neg_apply, Matrix.one_apply_eq,
        Function.comp_apply, x, y, px, py]
      ring
    have hpos : 0 < u ⬝ᵥ (H *ᵥ u) -
        (acomLaggedRmsStateBlock f (fun p ↦ -f p) (1 / 4) 1 0 0 *ᵥ u) ⬝ᵥ
          (H *ᵥ (acomLaggedRmsStateBlock f (fun p ↦ -f p) (1 / 4) 1 0 0 *ᵥ u)) := by
      rw [hdiff]
      by_cases hx : x = 0
      · by_cases hy : y = 0
        · rw [hx, hy]
          by_cases hpx : px = 0
          · have hpy : py ≠ 0 := fun h0 ↦ hu (funext fun r ↦ by
              rcases r with (i | j) | (i | j) <;> simp only [Fin.eq_zero]
              · exact hx
              · exact hy
              · exact hpx
              · exact h0)
            have : 0 < py ^ 2 := sq_pos_of_ne_zero hpy; nlinarith
          · have : 0 < px ^ 2 := sq_pos_of_ne_zero hpx; nlinarith [sq_nonneg py]
        · have : 0 < y ^ 2 := sq_pos_of_ne_zero hy
          nlinarith [sq_nonneg (px - (2 / 3 : ℝ) * x - (1 / 3 : ℝ) * y),
            sq_nonneg (py + (1 / 3 : ℝ) * x - (2 / 3 : ℝ) * y), sq_nonneg x]
      · have : 0 < x ^ 2 := sq_pos_of_ne_zero hx
        nlinarith [sq_nonneg (px - (2 / 3 : ℝ) * x - (1 / 3 : ℝ) * y),
          sq_nonneg (py + (1 / 3 : ℝ) * x - (2 / 3 : ℝ) * y), sq_nonneg y]
    linarith
  have hconv := acomLaggedRms_local_convergence_of_lyapunov (β₁ := 1 / 2) (β₂ := 1 / 2) hC2 hC2.neg
    hv0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one H hH hdec
  exact ⟨hxy_ne, hnash, hconv⟩

end Papers.arxiv_2304_10317
