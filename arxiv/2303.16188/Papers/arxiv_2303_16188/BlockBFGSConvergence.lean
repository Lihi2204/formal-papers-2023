module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengchang Liu, Cheng Chen, Luo Luo,
   "Symmetric Rank-$k$ Methods", arXiv:2303.16188, https://arxiv.org/abs/2303.16188v7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16188.BlockBFGSInvariant
public import Papers.arxiv_2303_16188.BlockBFGSMethod
public import Papers.arxiv_2303_16188.ProjectorBounds

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi

/-!
# Explicit Local Superlinear Convergence of Randomized Block BFGS and Block DFP

This module formalizes Theorem 5.5 and Appendix E
(`main.tex`, lines 1123–1140, 1561–1653) of Chengchang Liu, Cheng Chen, and Luo Luo,
*Symmetric Rank-$k$ Methods*, `arXiv:2303.16188`, for both randomized block BFGS
(`randBlockBFGSIter`) and randomized block DFP (`randBlockDFPIter`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_16188.integrable_div_newtonDecrement_randBlockBFGSIter`,
  `Papers.arxiv_2303_16188.integrable_div_newtonDecrement_randBlockDFPIter`:
  Bochner integrability of the one-step Newton decrement ratio $U \mapsto \lambda(x_{t+1}) /
  \lambda(x_t)$ under `stdGaussianSeqMeasure d k` for all $k \le d$.
- `Papers.arxiv_2303_16188.integral_div_newtonDecrement_randBlockBFGSIter_le_of_zero`,
  `Papers.arxiv_2303_16188.integral_div_newtonDecrement_randBlockDFPIter_le_of_zero`:
  the degenerate $k = 0$ bound $\mathbb{E}[\lambda(x_{t+1}) / \lambda(x_t)] \le 2 d \eta_0$
  for all $d \ge 1$ and $t \in \mathbb{N}$.
- Generic block quasi-Newton state (`bqnState`, `bqnPrefixState`, `bqnPrefixStepSum`),
  prefix measurability, infinite-product Fubini, one-step whitened-inverse Newton decrement
  bounds (`quasiNewton_step_whitenedInv_bound`), and pathwise `W_inv`/`ρ` bounds
  (`bqn_pathwise_W_rho_bounds`), used by `BlockBFGSFourVar` to establish Theorem 5.5.

## Source correspondence

- Section 5 (`main.tex`, lines 1123–1140) and Appendix E (`main.tex`, lines 1561–1653):
  Theorem 5.5.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace Filter Topology TauCeti.Probability
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace Papers.arxiv_2303_16188

/-! ### 1. Generic Block QN State, Prefix Measurability, Fubini, and `L²` Inequalities -/

/-- Generic randomized block quasi-Newton state recursion parameterized by an update rule `upd`. -/
def bqnState {d k : ℕ}
    (upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ
  | 0 => (x₀, G₀)
  | t + 1 =>
    let p := bqnState upd f M x₀ G₀ U t
    let x_next := qnNextPoint f p.1 p.2
    (x_next, upd (qnScaledEst f M p.1 p.2) (hessianMatrix f x_next) (U t))

/-- Initial state equation for `bqnState`. -/
@[simp]
theorem bqnState_zero {d k : ℕ}
    (upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    bqnState upd f M x₀ G₀ U 0 = (x₀, G₀) := by
  rw [bqnState]

/-- Step equation for `bqnState`. -/
@[simp]
theorem bqnState_succ {d k : ℕ}
    (upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    bqnState upd f M x₀ G₀ U (t + 1) =
      let p := bqnState upd f M x₀ G₀ U t
      let x_next := qnNextPoint f p.1 p.2
      (x_next, upd (qnScaledEst f M p.1 p.2) (hessianMatrix f x_next) (U t)) := by
  rw [bqnState]

/-- First-component step equation for `bqnState`. -/
theorem bqnState_succ_fst {d k : ℕ}
    (upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    (bqnState upd f M x₀ G₀ U (t + 1)).1 =
      qnNextPoint f (bqnState upd f M x₀ G₀ U t).1 (bqnState upd f M x₀ G₀ U t).2 := by
  rw [bqnState]

/-- Second-component step equation for `bqnState`. -/
theorem bqnState_succ_snd {d k : ℕ}
    (upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    (bqnState upd f M x₀ G₀ U (t + 1)).2 =
      upd (qnScaledEst f M (bqnState upd f M x₀ G₀ U t).1 (bqnState upd f M x₀ G₀ U t).2)
        (hessianMatrix f (bqnState upd f M x₀ G₀ U (t + 1)).1) (U t) := by
  rw [bqnState]

/-- Specialization of `bqnState` to `blockBFGSUpdate` agrees with `randBlockBFGSState`. -/
theorem bqnState_eq_randBlockBFGSState {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    bqnState blockBFGSUpdate f M x₀ G₀ U t = randBlockBFGSState f M x₀ G₀ U t := by
  induction t with
  | zero => rw [bqnState_zero, randBlockBFGSState_zero]
  | succ t ih =>
    rw [bqnState, randBlockBFGSState_succ, ih, qnNextPoint_def, qnScaledEst_def, qnNextPoint_def]

/-- Specialization of `bqnState` to `blockDFPUpdate` agrees with `randBlockDFPState`. -/
theorem bqnState_eq_randBlockDFPState {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    bqnState blockDFPUpdate f M x₀ G₀ U t = randBlockDFPState f M x₀ G₀ U t := by
  induction t with
  | zero => rw [bqnState_zero, randBlockDFPState_zero]
  | succ t ih =>
    rw [bqnState, randBlockDFPState_succ, ih, qnNextPoint_def, qnScaledEst_def, qnNextPoint_def]

/-- Finite-prefix version of `bqnState` depending only on the first `t` sketching matrices. -/
def bqnPrefixState {d k : ℕ}
    (upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) :
    (t : ℕ) → (Finset.range t → Matrix (Fin d) (Fin k) ℝ) →
      EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ
  | 0, _ => (x₀, G₀)
  | t + 1, w =>
    let p := bqnPrefixState upd f M x₀ G₀ t
      (fun i ↦ w ⟨i.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩)
    let x_next := qnNextPoint f p.1 p.2
    (x_next, upd (qnScaledEst f M p.1 p.2) (hessianMatrix f x_next)
      (w ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t)⟩))

/-- `bqnState` at step `t` depends only on the prefix `(Finset.range t).restrict U`. -/
theorem bqnState_eq_prefix {d k : ℕ}
    (upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    bqnState upd f M x₀ G₀ U t =
      bqnPrefixState upd f M x₀ G₀ t ((Finset.range t).restrict U) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [bqnState, bqnPrefixState]
    rw [ih]
    rfl

/-- Finite-prefix cumulative step-length sum `∑_{j=0}^t M * r_j` depending only on the first `t`
sketching matrices. -/
def bqnPrefixStepSum {d k : ℕ}
    (upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) :
    (t : ℕ) → (Finset.range t → Matrix (Fin d) (Fin k) ℝ) → ℝ
  | 0, _ =>
    let x₁ := qnNextPoint f x₀ G₀
    M * localNorm f x₀ (x₁ - x₀)
  | t + 1, w =>
    let w' : Finset.range t → Matrix (Fin d) (Fin k) ℝ :=
      fun i ↦ w ⟨i.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩
    let p := bqnPrefixState upd f M x₀ G₀ (t + 1) w
    bqnPrefixStepSum upd f M x₀ G₀ t w' + M * localNorm f p.1 (qnNextPoint f p.1 p.2 - p.1)

/-- Equality between `bqnPrefixStepSum` evaluated on `(Finset.range t).restrict U` and the
cumulative sum `∑_{j=0}^t M * r_j` along `bqnState`. -/
theorem bqnPrefixStepSum_eq {d k : ℕ}
    (upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    bqnPrefixStepSum upd f M x₀ G₀ t ((Finset.range t).restrict U) =
      ∑ j ∈ Finset.range (t + 1),
        M * localNorm f (bqnState upd f M x₀ G₀ U j).1
          ((bqnState upd f M x₀ G₀ U (j + 1)).1 - (bqnState upd f M x₀ G₀ U j).1) := by
  induction t with
  | zero =>
    simp only [bqnPrefixStepSum, zero_add, Finset.sum_range_one, bqnState]
  | succ t ih =>
    dsimp only [bqnPrefixStepSum]
    rw [Finset.sum_range_succ, ← bqnState_eq_prefix]
    exact congrArg (· + _) ih

/-- Measurability of `gradient f` on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_gradient_bqn {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (gradient f) :=
  (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.measurable.comp (measurable_fderiv ℝ f)

/-- Measurability of `hessianMatrix f` on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_hessianMatrix_bqn {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (hessianMatrix f) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [hessianMatrix_apply]
  exact (ContinuousLinearMap.apply ℝ ℝ
    (EuclideanSpace.single i (1 : ℝ))).continuous.measurable.comp
      (measurable_fderiv_apply_const ℝ (fderiv ℝ f) (EuclideanSpace.single j (1 : ℝ)))

/-- Measurability of the composition `ω ↦ localNorm f (x ω) (v ω)`. -/
theorem measurable_localNorm_comp_bqn {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x v : Ω → EuclideanSpace ℝ (Fin d)}
    (hx : Measurable x) (hv : Measurable v) : Measurable (fun ω ↦ localNorm f (x ω) (v ω)) :=
  (funext fun _ ↦ localNorm_def f _ _) ▸
    measurable_weightedNorm_comp ((measurable_hessianMatrix_bqn f).comp hx) hv

/-- Measurability of the composition `ω ↦ newtonDecrement f (x ω)`. -/
theorem measurable_newtonDecrement_comp_bqn {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) :
    Measurable (fun ω ↦ newtonDecrement f (x ω)) :=
  (funext fun _ ↦ newtonDecrement_def f _) ▸ measurable_weightedNorm_comp
    (TauCeti.measurable_matrix_inv.comp ((measurable_hessianMatrix_bqn f).comp hx))
    ((measurable_gradient_bqn f).comp hx)

/-- Measurability of the composition `ω ↦ bfgsMeasure (A ω) (G ω)`. -/
theorem measurable_bfgsMeasure_comp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {A G : Ω → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable A) (hG : Measurable G) :
    Measurable (fun ω ↦ bfgsMeasure (A ω) (G ω)) := by
  have hm := TauCeti.measurable_matrix_mul.comp
    ((TauCeti.measurable_matrix_inv.comp hA).prodMk (hG.sub hA))
  simp only [bfgsMeasure_def, Matrix.trace, Matrix.diag_apply]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (Matrix.measurable_apply (i := i) (j := i)).comp hm

/-- Measurability of the quasi-Newton next-point map `ω ↦ qnNextPoint f (x ω) (G ω)`. -/
theorem measurable_qnNextPoint_bqn {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : Ω → EuclideanSpace ℝ (Fin d)}
    {G : Ω → Matrix (Fin d) (Fin d) ℝ} (hx : Measurable x) (hG : Measurable G) :
    Measurable (fun ω ↦ qnNextPoint f (x ω) (G ω)) := by
  simp_rw [qnNextPoint_def]
  exact hx.sub (measurable_toEuclideanCLM_apply
    (TauCeti.measurable_matrix_inv.comp hG) ((measurable_gradient_bqn f).comp hx))

/-- Measurability of the rescaled Hessian estimate `ω ↦ qnScaledEst f M (x ω) (G ω)`. -/
theorem measurable_qnScaledEst_bqn {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} {x : Ω → EuclideanSpace ℝ (Fin d)}
    {G : Ω → Matrix (Fin d) (Fin d) ℝ} (hx : Measurable x) (hG : Measurable G) :
    Measurable (fun ω ↦ qnScaledEst f M (x ω) (G ω)) := by
  simp_rw [qnScaledEst_def]
  exact continuous_smul.measurable.comp ((measurable_const.add (measurable_const.mul
    (measurable_localNorm_comp_bqn hx ((measurable_qnNextPoint_bqn hx hG).sub hx)))).prodMk hG)

/-- Measurability of `bqnPrefixState upd f M x₀ G₀ t`. -/
theorem measurable_bqnPrefixState {d k : ℕ}
    {upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hupd : ∀ {Ω : Type} [MeasurableSpace Ω]
      {G A : Ω → Matrix (Fin d) (Fin d) ℝ} {V : Ω → Matrix (Fin d) (Fin k) ℝ},
      Measurable G → Measurable A → Measurable V → Measurable (fun ω ↦ upd (G ω) (A ω) (V ω)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    Measurable (bqnPrefixState upd f M x₀ G₀ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    dsimp only [bqnPrefixState]
    have hproj : Measurable (fun (w : Finset.range (t + 1) → Matrix (Fin d) (Fin k) ℝ)
        (i : Finset.range t) ↦
        w ⟨i.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hp := ih.comp hproj
    have hx := measurable_qnNextPoint_bqn (f := f) hp.fst hp.snd
    exact hx.prodMk (hupd (measurable_qnScaledEst_bqn (f := f) (M := M) hp.fst hp.snd)
      ((measurable_hessianMatrix_bqn f).comp hx) (measurable_pi_apply _))

/-- Measurability of `U ↦ bqnState upd f M x₀ G₀ U t`. -/
theorem measurable_bqnState {d k : ℕ}
    {upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hupd : ∀ {Ω : Type} [MeasurableSpace Ω]
      {G A : Ω → Matrix (Fin d) (Fin d) ℝ} {V : Ω → Matrix (Fin d) (Fin k) ℝ},
      Measurable G → Measurable A → Measurable V → Measurable (fun ω ↦ upd (G ω) (A ω) (V ω)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    Measurable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦ bqnState upd f M x₀ G₀ U t) := by
  rw [show (fun U ↦ bqnState upd f M x₀ G₀ U t) =
      fun U ↦ bqnPrefixState upd f M x₀ G₀ t ((Finset.range t).restrict U) from
    funext fun U ↦ bqnState_eq_prefix upd f M x₀ G₀ U t]
  exact (measurable_bqnPrefixState hupd f M x₀ G₀ t).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)

/-- Measurability of `bqnPrefixStepSum upd f M x₀ G₀ t`. -/
theorem measurable_bqnPrefixStepSum {d k : ℕ}
    {upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hupd : ∀ {Ω : Type} [MeasurableSpace Ω]
      {G A : Ω → Matrix (Fin d) (Fin d) ℝ} {V : Ω → Matrix (Fin d) (Fin k) ℝ},
      Measurable G → Measurable A → Measurable V → Measurable (fun ω ↦ upd (G ω) (A ω) (V ω)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    Measurable (bqnPrefixStepSum upd f M x₀ G₀ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    dsimp only [bqnPrefixStepSum]
    have hproj : Measurable (fun (w : Finset.range (t + 1) → Matrix (Fin d) (Fin k) ℝ)
        (i : Finset.range t) ↦
        w ⟨i.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hp := measurable_bqnPrefixState hupd f M x₀ G₀ (t + 1)
    have hxn := measurable_qnNextPoint_bqn (f := f) hp.fst hp.snd
    exact (ih.comp hproj).add
      (measurable_const.mul (measurable_localNorm_comp_bqn hp.fst (hxn.sub hp.fst)))

/-- Almost surely under `stdGaussianSeqMeasure d k` (for `k ≤ d`), every sketching matrix `U t`
has invertible Gram matrix `(U t)ᵀ * U t`. -/
theorem ae_forall_stdGaussianSeq {d k : ℕ} (hkd : k ≤ d) :
    ∀ᵐ U ∂(stdGaussianSeqMeasure d k), ∀ t : ℕ, IsUnit ((U t)ᵀ * U t) := by
  rw [stdGaussianSeqMeasure_def, ae_all_iff]
  exact fun t ↦ (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ stdGaussianMatrix d k) t
    ).quasiMeasurePreserving.ae (ae_isUnit_transpose_mul_stdGaussianMatrix hkd)

/-- Almost-everywhere bounded Fubini disintegration for `Measure.infinitePi (fun _ ↦ ν)` separating
the coordinate `ω t` from the prefix `(Finset.range t).restrict ω`. -/
theorem integral_restrict_eval_infinitePi_ae {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (t : ℕ)
    {Φ : (Finset.range t → α) × α → ℝ} (hΦ_meas : Measurable Φ)
    {P : α → Prop} (hP : ∀ᵐ u ∂ν, P u) {B : ℝ} (hB : 0 ≤ B)
    (hΦ_bdd : ∀ (w : Finset.range t → α) (u : α),
      (∀ i, P (w i)) → P u → 0 ≤ Φ (w, u) ∧ Φ (w, u) ≤ B) :
    let μ := Measure.infinitePi fun _ : ℕ ↦ ν
    Integrable (fun ω ↦ Φ ((Finset.range t).restrict ω, ω t)) μ ∧
      Integrable (fun ω ↦ ∫ u, Φ ((Finset.range t).restrict ω, u) ∂ν) μ ∧
      ∫ ω, Φ ((Finset.range t).restrict ω, ω t) ∂μ =
        ∫ ω, (∫ u, Φ ((Finset.range t).restrict ω, u) ∂ν) ∂μ := by
  intro μ; let Ψ : (Finset.range t → α) × α → ℝ := fun p ↦ max 0 (min B (Φ p))
  have hΨ_meas : Measurable Ψ := measurable_const.max (measurable_const.min hΦ_meas)
  have hΨ_bdd : ∀ p, |Ψ p| ≤ B := fun p ↦ by
    rw [abs_of_nonneg (le_max_left _ _)]; exact max_le hB (min_le_left _ _)
  have hΨ_eq : ∀ (w : Finset.range t → α) (u : α), (∀ i, P (w i)) → P u → Ψ (w, u) = Φ (w, u) :=
    fun w u hw hu ↦ by
      obtain ⟨h0, h1⟩ := hΦ_bdd w u hw hu; dsimp only [Ψ]; rw [min_eq_right h1, max_eq_right h0]
  have hae_all : ∀ᵐ ω ∂μ, ∀ s : ℕ, P (ω s) := by
    rw [ae_all_iff]
    exact fun s ↦ (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ ν) s
      ).quasiMeasurePreserving.ae hP
  have hae_lhs : (fun ω ↦ Ψ ((Finset.range t).restrict ω, ω t)) =ᵐ[μ]
      fun ω ↦ Φ ((Finset.range t).restrict ω, ω t) :=
    hae_all.mono fun ω hω ↦ hΨ_eq _ _ (fun i ↦ hω i.1) (hω t)
  have hae_rhs : (fun ω ↦ ∫ u, Ψ ((Finset.range t).restrict ω, u) ∂ν) =ᵐ[μ]
      fun ω ↦ ∫ u, Φ ((Finset.range t).restrict ω, u) ∂ν :=
    hae_all.mono fun ω hω ↦ integral_congr_ae (hP.mono fun u hu ↦ hΨ_eq _ _ (fun i ↦ hω i.1) hu)
  have hm_res : Measurable ((Finset.range t).restrict : (ℕ → α) → _) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hInt_Ψ_lhs : Integrable (fun ω ↦ Ψ ((Finset.range t).restrict ω, ω t)) μ :=
    (integrable_const B).mono' (hΨ_meas.comp (hm_res.prodMk (measurable_pi_apply t))
      ).aestronglyMeasurable (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hΨ_bdd _))
  have hInt_Ψ_rhs : Integrable (fun ω ↦ ∫ u, Ψ ((Finset.range t).restrict ω, u) ∂ν) μ := by
    have hm := (hΨ_meas.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable.comp hm_res
    refine (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const B)
      (ae_of_all _ fun u ↦ (Real.norm_eq_abs _).trans_le (hΨ_bdd _))).trans (by simp))
  refine ⟨hInt_Ψ_lhs.congr hae_lhs, hInt_Ψ_rhs.congr hae_rhs, ?_⟩
  rw [← integral_congr_ae hae_lhs, ← integral_congr_ae hae_rhs]
  exact integral_restrict_eval_infinitePi ν t hΨ_meas hΨ_bdd

/-- Integrability of the pointwise product `f * g` from square-integrability of `f` and `g`. -/
theorem integrable_mul_of_sq_bqn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) :
    Integrable (fun ω ↦ f ω * g ω) μ := by
  refine ((hf2.add hg2).div_const 2).mono' (hf.mul hg).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
  constructor <;> nlinarith [sq_nonneg (f ω - g ω), sq_nonneg (f ω + g ω)]

/-- Cauchy–Schwarz inequality for real-valued square-integrable functions. -/
theorem integral_mul_le_sqrt_mul_sqrt_bqn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Z : Ω → ℝ} (hX2 : Integrable (fun ω ↦ X ω ^ 2) μ)
    (hZ2 : Integrable (fun ω ↦ Z ω ^ 2) μ) (hXZ : Integrable (fun ω ↦ X ω * Z ω) μ) :
    ∫ ω, X ω * Z ω ∂μ ≤ √(∫ ω, X ω ^ 2 ∂μ) * √(∫ ω, Z ω ^ 2 ∂μ) := by
  let EX2 := ∫ ω, X ω ^ 2 ∂μ; let EZ2 := ∫ ω, Z ω ^ 2 ∂μ
  have hEX2_nn : 0 ≤ EX2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hEZ2_nn : 0 ≤ EZ2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hzero {A B : Ω → ℝ} (hA2 : Integrable (fun ω ↦ A ω ^ 2) μ)
      (hA0 : ∫ ω, A ω ^ 2 ∂μ = 0) (hAB : ∫ ω, A ω * B ω ∂μ = ∫ ω, X ω * Z ω ∂μ) :
      ∫ ω, X ω * Z ω ∂μ ≤ √EX2 * √EZ2 := by
    have hae : (fun ω ↦ A ω * B ω) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hA2).mp hA0).mono fun ω hω ↦ by
        dsimp only at hω ⊢; rw [sq_eq_zero_iff.mp hω, zero_mul]
    rw [← hAB, integral_congr_ae hae, integral_zero]; positivity
  by_cases hEX0 : EX2 = 0
  · exact hzero hX2 hEX0 rfl
  · by_cases hEZ0 : EZ2 = 0
    · exact hzero hZ2 hEZ0 (integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _))
    · have hprod_pos : 0 < √EX2 * √EZ2 :=
        mul_pos (Real.sqrt_pos.mpr (lt_of_le_of_ne hEX2_nn (Ne.symm hEX0)))
          (Real.sqrt_pos.mpr (lt_of_le_of_ne hEZ2_nn (Ne.symm hEZ0)))
      have hsq_nn : 0 ≤ ∫ ω, (√EZ2 * X ω - √EX2 * Z ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (fun ω ↦ (√EZ2 * X ω - √EX2 * Z ω) ^ 2) =
          fun ω ↦ EZ2 * X ω ^ 2 - 2 * (√EX2 * √EZ2) * (X ω * Z ω) + EX2 * Z ω ^ 2 := by
        funext ω; ring_nf; rw [Real.sq_sqrt hEZ2_nn, Real.sq_sqrt hEX2_nn]; ring
      rw [hexp, integral_add (f := fun ω ↦ EZ2 * X ω ^ 2 - 2 * (√EX2 * √EZ2) * (X ω * Z ω))
          (g := fun ω ↦ EX2 * Z ω ^ 2) ((hX2.const_mul EZ2).sub (hXZ.const_mul _))
          (hZ2.const_mul EX2),
        integral_sub (f := fun ω ↦ EZ2 * X ω ^ 2) (g := fun ω ↦ 2 * (√EX2 * √EZ2) * (X ω * Z ω))
          (hX2.const_mul EZ2) (hXZ.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul] at hsq_nn
      have hEXZ : EX2 * EZ2 = (√EX2 * √EZ2) * (√EX2 * √EZ2) := by
        calc EX2 * EZ2 = √EX2 ^ 2 * √EZ2 ^ 2 := by rw [Real.sq_sqrt hEX2_nn, Real.sq_sqrt hEZ2_nn]
          _ = (√EX2 * √EZ2) * (√EX2 * √EZ2) := by ring
      change 0 ≤ EZ2 * EX2 - 2 * (√EX2 * √EZ2) * (∫ ω, X ω * Z ω ∂μ) + EX2 * EZ2 at hsq_nn
      nlinarith

/-- Minkowski `L²` triangle inequality for real-valued square-integrable functions. -/
theorem sqrt_integral_add_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Z : Ω → ℝ} (hX : Measurable X) (hZ : Measurable Z)
    (hX2 : Integrable (fun ω ↦ X ω ^ 2) μ) (hZ2 : Integrable (fun ω ↦ Z ω ^ 2) μ) :
    √(∫ ω, (X ω + Z ω) ^ 2 ∂μ) ≤ √(∫ ω, X ω ^ 2 ∂μ) + √(∫ ω, Z ω ^ 2 ∂μ) := by
  have hXZ := integrable_mul_of_sq_bqn hX hZ hX2 hZ2
  have hcs := integral_mul_le_sqrt_mul_sqrt_bqn hX2 hZ2 hXZ
  have hEX2_nn : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hEZ2_nn : 0 ≤ ∫ ω, Z ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hle : ∫ ω, (X ω + Z ω) ^ 2 ∂μ ≤ (√(∫ ω, X ω ^ 2 ∂μ) + √(∫ ω, Z ω ^ 2 ∂μ)) ^ 2 := by
    rw [show (fun ω ↦ (X ω + Z ω) ^ 2) = fun ω ↦ X ω ^ 2 + 2 * (X ω * Z ω) + Z ω ^ 2 from
        funext fun ω ↦ by ring,
      integral_add (f := fun ω ↦ X ω ^ 2 + 2 * (X ω * Z ω)) (g := fun ω ↦ Z ω ^ 2)
        (hX2.add (hXZ.const_mul 2)) hZ2,
      integral_add hX2 (hXZ.const_mul 2), integral_const_mul]
    nlinarith [Real.sq_sqrt hEX2_nn, Real.sq_sqrt hEZ2_nn]
  exact (Real.sqrt_le_sqrt hle).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-! ### 2. One-Step Whitened-Inverse Newton Decrement Bound and Algebraic Identities -/

private lemma posDef_of_le_bqn {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hAB : A ≤ B) : B.PosDef := by
  simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hAB)

private lemma cfc_sqrt_inv_identities_bqn {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    let Q := CFC.sqrt H; let S := Q * H⁻¹
    Q.IsSymm ∧ S.IsSymm ∧ Q * Q = H ∧ S * S = H⁻¹ ∧ S * Q = 1 ∧ Q * S = 1 ∧ S * H * S = 1 := by
  intro Q S
  have hQ_symm : Q.IsSymm := (posDef_cfc_sqrt_real hH).isHermitian.isSymm
  have hQQ : Q * Q = H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have hH_unit : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  have hHH_inv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH_unit
  have hH_invH : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hH_unit
  have hQH : Q * H = H * Q := by rw [← hQQ, Matrix.mul_assoc]
  have hHinvQ : H⁻¹ * Q = Q * H⁻¹ := by
    calc H⁻¹ * Q = H⁻¹ * (Q * (H * H⁻¹)) := by rw [hHH_inv, Matrix.mul_one]
      _ = (H⁻¹ * (H * Q)) * H⁻¹ := by simp only [Matrix.mul_assoc, ← hQH]
      _ = Q * H⁻¹ := by simp only [← Matrix.mul_assoc, hH_invH, Matrix.one_mul]
  have hS_symm : S.IsSymm := by
    change (Q * H⁻¹)ᵀ = Q * H⁻¹
    rw [transpose_mul, hH.inv.isHermitian.isSymm.eq, hQ_symm.eq, hHinvQ]
  have hSQ : S * Q = 1 := by
    change (Q * H⁻¹) * Q = 1; rw [← hHinvQ, Matrix.mul_assoc, hQQ, hH_invH]
  have hQS : Q * S = 1 := by
    change Q * (Q * H⁻¹) = 1; rw [← Matrix.mul_assoc, hQQ, hHH_inv]
  have hSS : S * S = H⁻¹ := by
    calc S * S = (Q * Q) * (H⁻¹ * H⁻¹) := by
          simp only [S, Matrix.mul_assoc]; rw [← Matrix.mul_assoc H⁻¹ Q, hHinvQ, Matrix.mul_assoc]
      _ = H⁻¹ := by rw [hQQ, ← Matrix.mul_assoc, hHH_inv, Matrix.one_mul]
  have hSHS : S * H * S = 1 := by
    rw [← hQQ, show S * (Q * Q) * S = (S * Q) * (Q * S) by simp only [Matrix.mul_assoc],
      hSQ, hQS, Matrix.mul_one]
  exact ⟨hQ_symm, hS_symm, hQQ, hSS, hSQ, hQS, hSHS⟩

private lemma inv_le_smul_inv_posDef_bqn {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : 0 < c) (hA : A.PosDef) (hB : B.PosDef) (h : A ≤ c • B) : B⁻¹ ≤ c • A⁻¹ := by
  let I : Matrix (Fin d) (Fin d) ℝ := 1
  have hB_smul_pd : (c • B).PosDef := hB.smul hc
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hAinv_pinv : A⁻¹.hermitianPseudoInverse = A := by
    rw [Matrix.hermitianPseudoInverse_of_posDef hA.inv, Matrix.nonsing_inv_nonsing_inv A hA_unit]
  have hcB_inv : (c • B)⁻¹ = c⁻¹ • B⁻¹ := by
    have hmul : (c • B) * (c⁻¹ • B⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
        Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.det_pos.ne')]
    simpa only [Matrix.mul_assoc, hmul, Matrix.mul_one, Matrix.one_mul] using
      congrArg (· * (c⁻¹ • B⁻¹))
        (Matrix.nonsing_inv_mul (c • B) (isUnit_iff_ne_zero.mpr hB_smul_pd.det_pos.ne'))
  have hblock : (Matrix.fromBlocks (c • B) I Iᵀ A⁻¹).PosSemidef := by
    rw [Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂]
    refine ⟨hA.inv.posSemidef, ?_, ?_⟩
    · rw [hAinv_pinv, Matrix.nonsing_inv_mul A hA_unit, sub_self, Matrix.mul_zero]
    · simpa only [I, hAinv_pinv, transpose_one, Matrix.one_mul, Matrix.mul_one] using
        Matrix.le_iff.mp h
  have h11 := (Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₁₁.mp hblock).2.2
  simp only [I, Matrix.hermitianPseudoInverse_of_posDef hB_smul_pd, hcB_inv, transpose_one,
    Matrix.one_mul, Matrix.mul_one] at h11
  have h2 : c • (c⁻¹ • B⁻¹) ≤ c • A⁻¹ := by rw [Matrix.le_iff, ← smul_sub]; exact h11.smul hc.le
  rwa [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at h2

private lemma conj_le_conj_symm_bqn {d : ℕ} {A B S : Matrix (Fin d) (Fin d) ℝ}
    (hAB : A ≤ B) (hS : S.IsSymm) : S * A * S ≤ S * B * S := by
  rw [Matrix.le_iff, show S * B * S - S * A * S = S * (B - A) * S by
    rw [Matrix.mul_sub, Matrix.sub_mul]]
  simpa only [conjTranspose_eq_transpose_of_trivial, hS.eq] using
    (Matrix.le_iff.mp hAB).conjTranspose_mul_mul_same S

private lemma opNorm_le_of_symm_Icc {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hD : D.IsSymm) (hlo : -c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ D)
    (hhi : D ≤ c • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) D‖ ≤ c := by
  have hDh : D.IsHermitian := isHermitian_iff_isSymm.mpr hD
  refine opNorm_le_of_orthonormalBasis hDh.eigenvectorBasis hc
    (fun j ↦ hDh.mulVec_eigenvectorBasis j) fun j ↦ ?_
  set e := (hDh.eigenvectorBasis j).ofLp
  have he1 : e ⬝ᵥ e = 1 := by
    have hsq : ‖hDh.eigenvectorBasis j‖ ^ 2 = e ⬝ᵥ e := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, e, sq]
    rw [← hsq, hDh.eigenvectorBasis.orthonormal.1 j, one_pow]
  have hquad : e ⬝ᵥ (D *ᵥ e) = hDh.eigenvalues j := by
    rw [hDh.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, he1, mul_one]
  have h1 := (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg e
  have h2 := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg e
  simp only [star_trivial, sub_mulVec, smul_mulVec, neg_smul, neg_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_neg, dotProduct_smul, smul_eq_mul, he1, hquad] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma intervalIntegral_sum_finset_bqn {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (a b : ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    ∫ t in a..b, (∑ i ∈ s, g i t) = ∑ i ∈ s, ∫ t in a..b, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hcs : Continuous (fun t ↦ ∑ j ∈ s, g j t) := by
      have := fun j hj ↦ hg j (Finset.mem_insert_of_mem hj); fun_prop
    rw [intervalIntegral.integral_add ((hg i (Finset.mem_insert_self i s)).intervalIntegrable a b)
      (hcs.intervalIntegrable a b), ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

/-- Rewrites `‖(1 - A^{1/2} G⁻¹ A^{1/2}) (A^{-1/2} g)‖` as the `A`-weighted norm
`weightedNorm A ((A⁻¹ - G⁻¹) g)`, avoiding matrix square roots in measurability proofs. -/
theorem norm_one_sub_whitenedInv_eq_weightedNorm {d : ℕ}
    {A G : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (g : EuclideanSpace ℝ (Fin d)) :
    let S_A := CFC.sqrt A
    let v := toEuclideanCLM (𝕜 := ℝ) (S_A * A⁻¹) g
    ‖toEuclideanCLM (𝕜 := ℝ) (1 - S_A * G⁻¹ * S_A) v‖ =
      weightedNorm A (toEuclideanCLM (𝕜 := ℝ) (A⁻¹ - G⁻¹) g) := by
  dsimp only; obtain ⟨_, _, hQQ, _, _, _, _⟩ := cfc_sqrt_inv_identities_bqn hA
  have hmat : (1 - CFC.sqrt A * G⁻¹ * CFC.sqrt A) * (CFC.sqrt A * A⁻¹) =
      CFC.sqrt A * (A⁻¹ - G⁻¹) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]; congr 1
    calc CFC.sqrt A * G⁻¹ * CFC.sqrt A * (CFC.sqrt A * A⁻¹)
        = CFC.sqrt A * G⁻¹ * ((CFC.sqrt A * CFC.sqrt A) * A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = CFC.sqrt A * G⁻¹ * (A * A⁻¹) := by rw [hQQ]
      _ = CFC.sqrt A * G⁻¹ := by
          rw [Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), Matrix.mul_one]
  rw [← toEuclideanCLM_mul_apply, hmat, toEuclideanCLM_mul_apply,
    weightedNorm_eq_norm_sqrt hA.posSemidef]

/-- Rewrites `‖(1 - P_hat) (A^{-1/2} g)‖` as the `A`-weighted norm
`weightedNorm A ((A⁻¹ - V (Vᵀ A V)⁻¹ Vᵀ) g)`, avoiding matrix square roots in measurability. -/
theorem norm_one_sub_whitenedProj_eq_weightedNorm {d k : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (V : Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    let S_A := CFC.sqrt A; let U_hat := S_A * V
    let P_hat := U_hat * (U_hatᵀ * U_hat)⁻¹ * U_hatᵀ
    let v := toEuclideanCLM (𝕜 := ℝ) (S_A * A⁻¹) g
    ‖toEuclideanCLM (𝕜 := ℝ) (1 - P_hat) v‖ =
      weightedNorm A (toEuclideanCLM (𝕜 := ℝ) (A⁻¹ - V * (Vᵀ * A * V)⁻¹ * Vᵀ) g) := by
  dsimp only; obtain ⟨hQ_symm, _, hQQ, _, _, _, _⟩ := cfc_sqrt_inv_identities_bqn hA
  have hgram : (CFC.sqrt A * V)ᵀ * (CFC.sqrt A * V) = Vᵀ * A * V := by
    rw [transpose_mul, hQ_symm.eq, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt A), hQQ,
      ← Matrix.mul_assoc]
  have hmat : (1 - CFC.sqrt A * V * ((CFC.sqrt A * V)ᵀ * (CFC.sqrt A * V))⁻¹ *
      (CFC.sqrt A * V)ᵀ) * (CFC.sqrt A * A⁻¹) =
      CFC.sqrt A * (A⁻¹ - V * (Vᵀ * A * V)⁻¹ * Vᵀ) := by
    rw [hgram, transpose_mul, hQ_symm.eq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]; congr 1
    calc CFC.sqrt A * V * (Vᵀ * A * V)⁻¹ * (Vᵀ * CFC.sqrt A) * (CFC.sqrt A * A⁻¹)
        = CFC.sqrt A * V * (Vᵀ * A * V)⁻¹ * Vᵀ * ((CFC.sqrt A * CFC.sqrt A) * A⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = CFC.sqrt A * V * (Vᵀ * A * V)⁻¹ * Vᵀ * (A * A⁻¹) := by rw [hQQ]
      _ = CFC.sqrt A * (V * (Vᵀ * A * V)⁻¹ * Vᵀ) := by
          rw [Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [← toEuclideanCLM_mul_apply, hmat, toEuclideanCLM_mul_apply,
    weightedNorm_eq_norm_sqrt hA.posSemidef]

/-- One-step whitened-inverse Newton decrement bound under strong self-concordance:
`‖v‖ = λ(x)`, `r ≤ λ(x)`, and `λ(x_next) ≤ (1 + M r / 2) * (‖(1 - W) v‖ + M r² / 2)`. -/
theorem quasiNewton_step_whitenedInv_bound {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ M : ℝ} {x : EuclideanSpace ℝ (Fin d)} {G : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hHG : hessianMatrix f x ≤ G) :
    let H := hessianMatrix f x; let S_A := CFC.sqrt H
    let v := toEuclideanCLM (𝕜 := ℝ) (S_A * H⁻¹) (gradient f x)
    let W := S_A * G⁻¹ * S_A; let x_next := qnNextPoint f x G
    let r := localNorm f x (x_next - x)
    ‖v‖ = newtonDecrement f x ∧ r ≤ newtonDecrement f x ∧
      newtonDecrement f x_next ≤
        (1 + M * r / 2) * (‖toEuclideanCLM (𝕜 := ℝ) (1 - W) v‖ + M * r ^ 2 / 2) := by
  intro H S_A v W x_next r
  have hH_pd := posDef_hessianMatrix hf hμ (h2f x)
  have hHnext_pd := posDef_hessianMatrix hf hμ (h2f x_next)
  have hG_pd := posDef_of_le_bqn hH_pd hHG
  obtain ⟨hQ_symm, hS_symm, _, hSS, hSQ, hQS, hSHS⟩ := cfc_sqrt_inv_identities_bqn hH_pd
  let S := S_A * H⁻¹; have hST : Sᵀ = S := hS_symm.eq; have hQT : S_Aᵀ = S_A := hQ_symm.eq
  have hwn_S : ∀ u : EuclideanSpace ℝ (Fin d),
      weightedNorm H⁻¹ u = ‖toEuclideanCLM (𝕜 := ℝ) S u‖ := fun u ↦ by
    refine (sq_eq_sq₀ (weightedNorm_nonneg _ _) (norm_nonneg _)).mp ?_
    rw [sq_weightedNorm_of_posSemidef hH_pd.inv.posSemidef, EuclideanSpace.norm_sq_eq,
      show ∑ i : Fin d, ‖(toEuclideanCLM (𝕜 := ℝ) S u).ofLp i‖ ^ 2 =
        (S *ᵥ u.ofLp) ⬝ᵥ (S *ᵥ u.ofLp) by simp [dotProduct, sq]]
    rw [← hSS, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hST]
  have hv_norm : ‖v‖ = newtonDecrement f x := by rw [newtonDecrement_def, hwn_S]
  let s : EuclideanSpace ℝ (Fin d) := x_next - x
  have hs_eq : s = -toEuclideanCLM (𝕜 := ℝ) G⁻¹ (gradient f x) := by
    dsimp only [s, x_next]; rw [qnNextPoint_def]; abel
  have hWv_eq : toEuclideanCLM (𝕜 := ℝ) W v =
      toEuclideanCLM (𝕜 := ℝ) S_A (toEuclideanCLM (𝕜 := ℝ) G⁻¹ (gradient f x)) := by
    dsimp only [W, v]; rw [← toEuclideanCLM_mul_apply, ← toEuclideanCLM_mul_apply]
    congr 1; rw [Matrix.mul_assoc, Matrix.mul_assoc, hQS, Matrix.mul_one]
  have hr_eq : r = ‖toEuclideanCLM (𝕜 := ℝ) W v‖ := by
    dsimp only [r]; rw [localNorm_def, show x_next - x = s from rfl, hs_eq, weightedNorm_neg,
      weightedNorm_eq_norm_sqrt hH_pd.posSemidef, hWv_eq]
  have hW_symm : W.IsSymm := by
    change (S_A * G⁻¹ * S_A)ᵀ = S_A * G⁻¹ * S_A
    rw [transpose_mul, transpose_mul, hQT, hG_pd.inv.isHermitian.isSymm.eq, Matrix.mul_assoc]
  have hW_hi : W ≤ (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hGinv := inv_le_smul_inv_posDef_bqn one_pos hH_pd hG_pd (by simpa using hHG)
    rw [one_smul] at hGinv; simpa only [hSQ] using conj_le_conj_symm_bqn hGinv hQ_symm
  have hW_lo : -(1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ W :=
    (Matrix.le_iff.mpr (by
      rw [neg_smul, one_smul, zero_sub, neg_neg]; exact Matrix.PosSemidef.one)).trans
      (Matrix.le_iff.mpr (by
        simpa only [sub_zero, conjTranspose_eq_transpose_of_trivial, hQT] using
          hG_pd.inv.posSemidef.conjTranspose_mul_mul_same S_A))
  have hr_le : r ≤ newtonDecrement f x := by
    rw [hr_eq, ← hv_norm]
    exact (ContinuousLinearMap.le_opNorm _ v).trans ((mul_le_mul_of_nonneg_right
      (opNorm_le_of_symm_Icc zero_le_one hW_symm hW_lo (by simpa using hW_hi))
      (norm_nonneg v)).trans_eq (one_mul _))
  have hcont_entry : ∀ i j : Fin d, Continuous (fun t : ℝ ↦ hessianMatrix f (x + t • s) i j) :=
    fun i j ↦ ((continuous_hessianMatrix_of_stronglySelfConcordant hf h2f hSC).comp
      (continuous_const.add (continuous_id.smul continuous_const))).matrix_elem i j
  let H_int : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, hessianMatrix f (x + t • s) i j
  have hHint_symm : H_int.IsSymm := by
    ext i j; simp only [H_int, transpose_apply, of_apply]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      have hsym := (isSymm_hessianMatrix hf (h2f (x + t • s))).eq
      simpa [transpose_apply] using congrFun (congrFun hsym i) j
  have hgrad_ftc : (gradient f x_next - gradient f x).ofLp = H_int *ᵥ s.ofLp := by
    ext i; let P_i : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.proj i
    let φ : ℝ → ℝ := fun t ↦ P_i (gradient f (x + t • s))
    let φ' : ℝ → ℝ := fun t ↦ ∑ j : Fin d, hessianMatrix f (x + t • s) i j * s.ofLp j
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t _ ↦ by
      have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • s) s t := by
        simpa using ((hasDerivAt_id t).smul_const s).const_add x
      have hp := P_i.hasFDerivAt.comp_hasDerivAt t
        ((hasFDerivAt_gradient_hessianMatrix (h2f (x + t • s))).comp_hasDerivAt t hline)
      rwa [show P_i (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f (x + t • s)) s) = φ' t by
        change (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f (x + t • s)) s).ofLp i = φ' t
        simp [mulVec, dotProduct, φ']] at hp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by dsimp [φ']; fun_prop : Continuous φ').intervalIntegrable 0 1)
    have hφ1 : φ 1 = (gradient f x_next).ofLp i := by
      change (gradient f (x + (1 : ℝ) • s)).ofLp i = _
      rw [show x + (1 : ℝ) • s = x_next by dsimp [s]; rw [one_smul, add_sub_cancel]]
    have hφ0 : φ 0 = (gradient f x).ofLp i := by
      change (gradient f (x + (0 : ℝ) • s)).ofLp i = _; rw [zero_smul, add_zero]
    have hint_sum : ∫ t in (0 : ℝ)..1, φ' t = (H_int *ᵥ s.ofLp) i := by
      dsimp only [φ', H_int, mulVec]
      rw [intervalIntegral_sum_finset_bqn _ _ _ _ fun j _ ↦ by fun_prop]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [of_apply, intervalIntegral.integral_mul_const]
    rw [hφ1, hφ0, hint_sum] at hftc; simpa using hftc.symm
  have hHint_quad : ∀ w : Fin d → ℝ,
      w ⬝ᵥ (H_int *ᵥ w) = ∫ t in (0 : ℝ)..1, w ⬝ᵥ (hessianMatrix f (x + t • s) *ᵥ w) := fun w ↦ by
    rw [show (fun t : ℝ ↦ w ⬝ᵥ (hessianMatrix f (x + t • s) *ᵥ w)) =
        fun t : ℝ ↦ ∑ i : Fin d, ∑ j : Fin d, w i * (hessianMatrix f (x + t • s) i j * w j) by
      ext t; simp only [dotProduct, mulVec]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _]
    rw [intervalIntegral_sum_finset_bqn _ _ _ _ fun i _ ↦ by fun_prop]
    simp only [dotProduct, mulVec, H_int, of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral_sum_finset_bqn _ _ _ _ fun j _ ↦ by fun_prop, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  let c : ℝ := M * r / 2; have hr_nn : 0 ≤ r := localNorm_nonneg f x s
  have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg hSC.nonneg hr_nn) zero_le_two
  have hint_t : ∀ a : ℝ, ∫ t in (0 : ℝ)..1, (t * M * r) * a = c * a := fun a ↦ by
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ ↦ (τ ^ 2 / 2 * M * r) * a) ((t * M * r) * a) t := fun t _ ↦
      (((by convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring :
        HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / 2) t t).mul_const M).mul_const r).mul_const a
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun t : ℝ ↦ (t * M * r) * a).intervalIntegrable 0 1)]
    dsimp [c]; ring
  have hHint_Icc : -c • H ≤ H_int - H ∧ H_int - H ≤ c • H := by
    have hquad_pm : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ w : Fin d → ℝ,
        σ * (w ⬝ᵥ (H_int *ᵥ w) - w ⬝ᵥ (H *ᵥ w)) ≤ c * (w ⬝ᵥ (H *ᵥ w)) := fun σ hσ w ↦ by
      rw [hHint_quad w, ← hint_t (w ⬝ᵥ (H *ᵥ w))]
      have hc_q : Continuous (fun t : ℝ ↦ w ⬝ᵥ (hessianMatrix f (x + t • s) *ᵥ w)) := by
        simp only [dotProduct, mulVec]; fun_prop
      have hrew : σ * ((∫ t in (0 : ℝ)..1,
            w ⬝ᵥ (hessianMatrix f (x + t • s) *ᵥ w)) - w ⬝ᵥ (H *ᵥ w)) =
          ∫ t in (0 : ℝ)..1, σ * (w ⬝ᵥ (hessianMatrix f (x + t • s) *ᵥ w) - w ⬝ᵥ (H *ᵥ w)) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub (hc_q.intervalIntegrable 0 1) intervalIntegrable_const]
        simp
      rw [hrew]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1) fun t ⟨ht0, _⟩ ↦ ?_
      rcases hσ with rfl | rfl
      · have hsub := hSC.hessian_sub_le x (x + t • s) x x
        rw [show localNorm f x (x + t • s - x) = t * r by
          rw [add_sub_cancel_left, localNorm_def, weightedNorm_smul, abs_of_nonneg ht0,
            ← localNorm_def]] at hsub
        have hqd := (Matrix.le_iff.mp hsub).dotProduct_mulVec_nonneg w
        simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul] at hqd; dsimp only [H] at hqd ⊢; linarith
      · have hsub := hSC.hessian_sub_le (x + t • s) x x x
        rw [show localNorm f x (x - (x + t • s)) = t * r by
          rw [show x - (x + t • s) = (-t) • s by ext i; simp, localNorm_def, weightedNorm_smul,
            abs_of_nonpos (by linarith), neg_neg, ← localNorm_def]] at hsub
        have hqd := (Matrix.le_iff.mp hsub).dotProduct_mulVec_nonneg w
        simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul] at hqd; dsimp only [H] at hqd ⊢; linarith
    refine ⟨Matrix.le_iff.mpr (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (((isHermitian_iff_isSymm.mpr hHint_symm).sub hH_pd.isHermitian).sub
          (hH_pd.isHermitian.smul (IsSelfAdjoint.all _))) fun w ↦ by
        have h := hquad_pm (-1) (Or.inr rfl) w
        rw [star_trivial, show H_int - H - -c • H = H_int - H + c • H by
          rw [neg_smul, sub_neg_eq_add]]
        simp only [add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub,
          dotProduct_smul, smul_eq_mul]; linarith),
      Matrix.le_iff.mpr (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        ((hH_pd.isHermitian.smul (IsSelfAdjoint.all _)).sub
          ((isHermitian_iff_isSymm.mpr hHint_symm).sub hH_pd.isHermitian)) fun w ↦ by
        have h := hquad_pm 1 (Or.inl rfl) w
        simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul]; linarith)⟩
  let Y : Matrix (Fin d) (Fin d) ℝ := S * H_int * S; let D_Y : Matrix (Fin d) (Fin d) ℝ := 1 - Y
  have hDY_symm : D_Y.IsSymm := by
    have hY : Yᵀ = Y := by simp only [Y, transpose_mul, hST, hHint_symm.eq, Matrix.mul_assoc]
    change (1 - Y)ᵀ = 1 - Y; simp [hY]
  have hDY_hi : D_Y ≤ c • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hH_sub : H - H_int ≤ c • H := by
      rw [Matrix.le_iff, show c • H - (H - H_int) = (H_int - H) - (-c • H) by rw [neg_smul]; abel]
      exact Matrix.le_iff.mp hHint_Icc.1
    have hconj := conj_le_conj_symm_bqn hH_sub hS_symm
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] at hconj
    change S * H * S - Y ≤ c • (S * H * S) at hconj
    rwa [hSHS] at hconj
  have hDY_lo : -c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ D_Y := by
    have hc_conj := conj_le_conj_symm_bqn hHint_Icc.2 hS_symm
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] at hc_conj
    change Y - S * H * S ≤ c • (S * H * S) at hc_conj; rw [hSHS, Matrix.le_iff] at hc_conj
    rw [Matrix.le_iff, show D_Y - (-c • (1 : Matrix (Fin d) (Fin d) ℝ)) = c • 1 - (Y - 1) by
      dsimp [D_Y]; rw [neg_smul]; abel]
    exact hc_conj
  have hSg_next : toEuclideanCLM (𝕜 := ℝ) S (gradient f x_next) =
      toEuclideanCLM (𝕜 := ℝ) (1 - W) v +
        toEuclideanCLM (𝕜 := ℝ) D_Y (toEuclideanCLM (𝕜 := ℝ) W v) := by
    ext i
    have hg1 : (gradient f x_next).ofLp = (gradient f x).ofLp + H_int *ᵥ s.ofLp := by
      rw [← hgrad_ftc]; change (gradient f x_next).ofLp = (gradient f x).ofLp +
        ((gradient f x_next).ofLp - (gradient f x).ofLp); abel
    have hSH : S *ᵥ (H_int *ᵥ (G⁻¹ *ᵥ (gradient f x).ofLp)) =
        Y *ᵥ (toEuclideanCLM (𝕜 := ℝ) W v).ofLp := by
      rw [show (toEuclideanCLM (𝕜 := ℝ) W v).ofLp = S_A *ᵥ (G⁻¹ *ᵥ (gradient f x).ofLp) by
        rw [hWv_eq]; simp [mulVec_mulVec]]
      calc S *ᵥ (H_int *ᵥ (G⁻¹ *ᵥ (gradient f x).ofLp))
          = S *ᵥ (H_int *ᵥ ((S * S_A) *ᵥ (G⁻¹ *ᵥ (gradient f x).ofLp))) := by rw [hSQ, one_mulVec]
        _ = Y *ᵥ (S_A *ᵥ (G⁻¹ *ᵥ (gradient f x).ofLp)) := by
            simp only [Y, mulVec_mulVec, Matrix.mul_assoc]
    have hvec : S *ᵥ (gradient f x_next).ofLp =
        (1 - W) *ᵥ v.ofLp + D_Y *ᵥ (toEuclideanCLM (𝕜 := ℝ) W v).ofLp := by
      rw [hg1, show s.ofLp = -(G⁻¹ *ᵥ (gradient f x).ofLp) by simp [hs_eq],
        mulVec_add, mulVec_neg, mulVec_neg, hSH]
      change v.ofLp - Y *ᵥ (W *ᵥ v.ofLp) = (1 - W) *ᵥ v.ofLp + (1 - Y) *ᵥ (W *ᵥ v.ofLp)
      simp only [sub_mulVec, one_mulVec]; abel
    simpa only [toEuclideanCLM_apply, toLpLin_apply, PiLp.add_apply, Pi.add_apply] using
      congrFun hvec i
  have h1Mr_pos : 0 < 1 + M * r := by linarith [mul_nonneg hSC.nonneg hr_nn]
  have hHnext_inv_le : (hessianMatrix f x_next)⁻¹ ≤ (1 + M * r) • H⁻¹ := by
    refine inv_le_smul_inv_posDef_bqn h1Mr_pos hH_pd hHnext_pd ?_
    have hsub := hSC.hessian_sub_le x_next x x_next x
    rw [localNorm_sub_comm f x x x_next] at hsub; rw [Matrix.le_iff] at hsub ⊢
    rwa [show (1 + M * r) • hessianMatrix f x_next - H =
      (M * r) • hessianMatrix f x_next - (H - hessianMatrix f x_next) by
      rw [add_smul, one_smul]; abel]
  have hnorm_Sg_le : ‖toEuclideanCLM (𝕜 := ℝ) S (gradient f x_next)‖ ≤
      ‖toEuclideanCLM (𝕜 := ℝ) (1 - W) v‖ + M * r ^ 2 / 2 := by
    rw [hSg_next]; refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    calc ‖toEuclideanCLM (𝕜 := ℝ) D_Y (toEuclideanCLM (𝕜 := ℝ) W v)‖
        ≤ ‖toEuclideanCLM (𝕜 := ℝ) D_Y‖ * ‖toEuclideanCLM (𝕜 := ℝ) W v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ c * r := by
          rw [← hr_eq]
          exact mul_le_mul_of_nonneg_right
            (opNorm_le_of_symm_Icc hc_nn hDY_symm hDY_lo hDY_hi) hr_nn
      _ = M * r ^ 2 / 2 := by dsimp [c]; ring
  refine ⟨hv_norm, hr_le, ?_⟩
  calc newtonDecrement f x_next
      ≤ weightedNorm ((1 + M * r) • H⁻¹) (gradient f x_next) := by
        rw [newtonDecrement_def]; exact weightedNorm_mono hHnext_inv_le _
    _ = √(1 + M * r) * ‖toEuclideanCLM (𝕜 := ℝ) S (gradient f x_next)‖ := by
        rw [weightedNorm_smul_matrix h1Mr_pos.le, hwn_S]
    _ ≤ (1 + M * r / 2) * (‖toEuclideanCLM (𝕜 := ℝ) (1 - W) v‖ + M * r ^ 2 / 2) :=
        mul_le_mul ((Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (M * r)])).trans_eq
          (Real.sqrt_sq (by linarith))) hnorm_Sg_le (norm_nonneg _) (by linarith)

/-! ### 3. Integrability of One-Step Ratios and the Degenerate `k = 0` Case -/

/-- The Theorem 5.5 initialization `M λ(x₀) ≤ log 2 / (4 η₀ d)` (for `d ≥ 2`, `η₀ ≥ 1`)
implies the linear-convergence threshold `M λ(x₀) ≤ log (3 / 2) / (4 η₀)`. -/
theorem init_bfgs_implies_linear {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} (hd : 2 ≤ d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log 2 / (4 * η₀ * (d : ℝ))) :
    M * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀) := by
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog_le : Real.log 2 / 2 ≤ Real.log (3 / 2) := by
    have hpow : Real.log ((3 / 2 : ℝ) ^ 2) = 2 * Real.log (3 / 2) := by rw [Real.log_pow]; norm_num
    linarith [Real.log_le_log zero_lt_two (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)]
  have h1 : Real.log 2 / (4 * η₀ * (d : ℝ)) ≤ Real.log 2 / (8 * η₀) :=
    div_le_div_of_nonneg_left (Real.log_nonneg one_le_two) (by linarith) (by nlinarith)
  have h2 : Real.log 2 / (8 * η₀) = (Real.log 2 / 2) / (4 * η₀) := by ring
  exact hinit.trans (h1.trans (h2.trans_le (div_le_div_of_nonneg_right hlog_le (by linarith))))

private lemma bqnState_const_of_zero {d : ℕ}
    {upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin 0) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hzero : ∀ G A (V : Matrix (Fin d) (Fin 0) ℝ), upd G A V = G)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U₁ U₂ : ℕ → Matrix (Fin d) (Fin 0) ℝ) (t : ℕ) :
    bqnState upd f M x₀ G₀ U₁ t = bqnState upd f M x₀ G₀ U₂ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [bqnState, ih, hzero]

private lemma integrable_div_newtonDecrement_bqn {d k : ℕ}
    {upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hupd_meas : ∀ {Ω : Type} [MeasurableSpace Ω]
      {G A : Ω → Matrix (Fin d) (Fin d) ℝ} {V : Ω → Matrix (Fin d) (Fin k) ℝ},
      Measurable G → Measurable A → Measurable V →
      Measurable (fun ω ↦ upd (G ω) (A ω) (V ω)))
    (hupd_zero : k = 0 → ∀ G A (V : Matrix (Fin d) (Fin k) ℝ), upd G A V = G)
    (hupd_self_ae : k = d → ∀ᵐ U ∂(stdGaussianSeqMeasure d k), ∀ s : ℕ, 1 ≤ s →
      (bqnState upd f M x₀ G₀ U s).2 = hessianMatrix f (bqnState upd f M x₀ G₀ U s).1)
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_le : k ≤ d) (hη₀ : 1 ≤ η₀)
    (hlin : 2 ≤ d → ∀ U : ℕ → Matrix (Fin d) (Fin k) ℝ, (∀ s, IsUnit ((U s)ᵀ * U s)) →
      ∀ s : ℕ, hessianMatrix f (bqnState upd f M x₀ G₀ U s).1 ≤ (bqnState upd f M x₀ G₀ U s).2 ∧
        (bqnState upd f M x₀ G₀ U s).2 ≤
          (3 * η₀ / 2) • hessianMatrix f (bqnState upd f M x₀ G₀ U s).1 ∧
        newtonDecrement f (bqnState upd f M x₀ G₀ U s).1 ≤
          (1 - 1 / (2 * η₀)) ^ s * newtonDecrement f x₀) (t : ℕ) :
    Integrable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦
      newtonDecrement f (bqnState upd f M x₀ G₀ U (t + 1)).1 /
        newtonDecrement f (bqnState upd f M x₀ G₀ U t).1)
      (stdGaussianSeqMeasure d k) := by
  have hf := hL.differentiable
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hconst : (fun U : ℕ → Matrix (Fin d) (Fin 0) ℝ ↦
        newtonDecrement f (bqnState upd f M x₀ G₀ U (t + 1)).1 /
          newtonDecrement f (bqnState upd f M x₀ G₀ U t).1) =
        fun _ ↦ newtonDecrement f (bqnState upd f M x₀ G₀ 0 (t + 1)).1 /
          newtonDecrement f (bqnState upd f M x₀ G₀ 0 t).1 := funext fun U ↦ by
      rw [bqnState_const_of_zero (hupd_zero rfl) f M x₀ G₀ U 0 (t + 1),
        bqnState_const_of_zero (hupd_zero rfl) f M x₀ G₀ U 0 t]
    rw [hconst]; exact integrable_const _
  · by_cases hd2 : 2 ≤ d
    · have hmeas : ∀ s, Measurable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦
          newtonDecrement f (bqnState upd f M x₀ G₀ U s).1) := fun s ↦
        measurable_newtonDecrement_comp_bqn (measurable_bqnState hupd_meas f M x₀ G₀ s).fst
      let L0 := M * newtonDecrement f x₀
      have hL0_nn : 0 ≤ L0 := mul_nonneg hSC.nonneg (newtonDecrement_nonneg f x₀)
      refine (integrable_const ((1 + L0 / 2) * (3 * η₀ / 2 - 1 + L0 / 2))).mono'
        ((hmeas (t + 1)).div (hmeas t)).aestronglyMeasurable ?_
      filter_upwards [ae_forall_stdGaussianSeq hk_le] with U hU
      have hnn := div_nonneg (newtonDecrement_nonneg f (bqnState upd f M x₀ G₀ U (t + 1)).1)
        (newtonDecrement_nonneg f (bqnState upd f M x₀ G₀ U t).1)
      rw [Real.norm_of_nonneg hnn]
      rcases (newtonDecrement_nonneg f (bqnState upd f M x₀ G₀ U t).1).eq_or_lt with h0 | hpos
      · rw [← h0, div_zero]; exact mul_nonneg (by linarith) (by linarith)
      · rw [div_le_iff₀ hpos]; obtain ⟨hlo, hhi, hlam⟩ := hlin hd2 U hU t
        have h1 := quasiNewton_step_one_add_le (δ := 3 * η₀ / 2 - 1) hf h2f hμ hSC
          (by linarith) hlo (by simpa only [add_sub_cancel] using hhi)
        dsimp only at h1
        have hpow : (1 - 1 / (2 * η₀)) ^ t ≤ 1 := pow_le_one₀
          (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith)))
          (sub_le_self _ (by positivity))
        set r := localNorm f (bqnState upd f M x₀ G₀ U t).1
          (qnNextPoint f (bqnState upd f M x₀ G₀ U t).1 (bqnState upd f M x₀ G₀ U t).2 -
            (bqnState upd f M x₀ G₀ U t).1)
        have hMr_nn : 0 ≤ M * r := mul_nonneg hSC.nonneg (localNorm_nonneg f _ _)
        have hMr : M * r ≤ L0 := mul_le_mul_of_nonneg_left
          ((quasiNewton_step_whitenedInv_bound hf h2f hμ hSC hlo).2.1.trans
            (hlam.trans (by nlinarith [newtonDecrement_nonneg f x₀]))) hSC.nonneg
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)) hpos.le)
    · have hkd : k = d := by omega
      let newtonPt : ℕ → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ :=
        Nat.rec (x₀, G₀) fun _ p ↦ let x' := qnNextPoint f p.1 p.2; (x', hessianMatrix f x')
      refine (integrable_const (newtonDecrement f (newtonPt (t + 1)).1 /
        newtonDecrement f (newtonPt t).1)).congr ?_
      filter_upwards [hupd_self_ae hkd] with U hU
      have heq_s : ∀ s, bqnState upd f M x₀ G₀ U s = newtonPt s := fun s ↦ by
        induction s with
        | zero => rfl
        | succ s ih =>
          have hx : (bqnState upd f M x₀ G₀ U (s + 1)).1 = (newtonPt (s + 1)).1 := by
            simp only [bqnState, newtonPt, ih]
          exact Prod.ext hx (by rw [hU (s + 1) (Nat.succ_le_succ (Nat.zero_le s)), hx])
      rw [heq_s (t + 1), heq_s t]

/-- Bochner integrability of the one-step Newton decrement ratio for randomized block BFGS under
`stdGaussianSeqMeasure d k` for all `k ≤ d`. -/
theorem integrable_div_newtonDecrement_randBlockBFGSIter {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_le : k ≤ d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log 2 / (4 * η₀ * (d : ℝ)))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀) (t : ℕ) :
    Integrable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦
      newtonDecrement f (randBlockBFGSIter f M x₀ G₀ U (t + 1)) /
        newtonDecrement f (randBlockBFGSIter f M x₀ G₀ U t))
      (stdGaussianSeqMeasure d k) := by
  simp only [randBlockBFGSIter_def, ← bqnState_eq_randBlockBFGSState]
  exact integrable_div_newtonDecrement_bqn (fun hG hA hV ↦ measurable_blockBFGSUpdate hG hA hV)
    (fun hk G A V ↦ by subst hk; exact blockBFGSUpdate_zero_cols G A V)
    (fun hk ↦ by
      subst hk; rw [stdGaussianSeqMeasure_def]
      exact (ae_randBlockBFGSIter_self_le_sq hL.differentiable h2f hμ hSC hG₀_lo).mono
        fun U hU s hs ↦ by
          simpa only [randBlockBFGSIter_def, randBlockBFGSEst_def,
            bqnState_eq_randBlockBFGSState] using (hU s hs).1)
    h2f hL hμ hSC hk_le hη₀
    (fun hd2 U hU s ↦ by
      simpa only [randBlockBFGSIter_def, randBlockBFGSEst_def, bqnState_eq_randBlockBFGSState] using
        randBlockBFGS_linear_convergence hL.differentiable h2f hμ hSC hη₀
          (init_bfgs_implies_linear hd2 hη₀ hinit) hG₀_lo hG₀_hi hU s) t

/-- Bochner integrability of the one-step Newton decrement ratio for randomized block DFP under
`stdGaussianSeqMeasure d k` for all `k ≤ d`. -/
theorem integrable_div_newtonDecrement_randBlockDFPIter {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_le : k ≤ d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log 2 / (4 * η₀ * (d : ℝ)))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀) (t : ℕ) :
    Integrable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦
      newtonDecrement f (randBlockDFPIter f M x₀ G₀ U (t + 1)) /
        newtonDecrement f (randBlockDFPIter f M x₀ G₀ U t))
      (stdGaussianSeqMeasure d k) := by
  simp only [randBlockDFPIter_def, ← bqnState_eq_randBlockDFPState]
  exact integrable_div_newtonDecrement_bqn (fun hG hA hV ↦ measurable_blockDFPUpdate hG hA hV)
    (fun hk G A V ↦ by subst hk; exact blockDFPUpdate_zero_cols G A V)
    (fun hk ↦ by
      subst hk; rw [stdGaussianSeqMeasure_def]
      exact (ae_randBlockDFPIter_self_le_sq hL.differentiable h2f hμ hSC hG₀_lo).mono
        fun U hU s hs ↦ by
          simpa only [randBlockDFPIter_def, randBlockDFPEst_def,
            bqnState_eq_randBlockDFPState] using (hU s hs).1)
    h2f hL hμ hSC hk_le hη₀
    (fun hd2 U hU s ↦ by
      simpa only [randBlockDFPIter_def, randBlockDFPEst_def, bqnState_eq_randBlockDFPState] using
        randBlockDFP_linear_convergence hL.differentiable h2f hμ hSC hη₀
          (init_bfgs_implies_linear hd2 hη₀ hinit) hG₀_lo hG₀_hi hU s) t

private lemma div_newtonDecrement_bqn_le_one_of_zero {d : ℕ}
    {upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin 0) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hupd_zero : ∀ G A (V : Matrix (Fin d) (Fin 0) ℝ), upd G A V = G)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hd : 1 ≤ d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log 2 / (4 * η₀ * (d : ℝ)))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (hlin : 2 ≤ d → ∀ U : ℕ → Matrix (Fin d) (Fin 0) ℝ, (∀ s, IsUnit ((U s)ᵀ * U s)) →
      ∀ s : ℕ, hessianMatrix f (bqnState upd f M x₀ G₀ U s).1 ≤ (bqnState upd f M x₀ G₀ U s).2 ∧
        (bqnState upd f M x₀ G₀ U s).2 ≤
          (3 * η₀ / 2) • hessianMatrix f (bqnState upd f M x₀ G₀ U s).1 ∧
        newtonDecrement f (bqnState upd f M x₀ G₀ U s).1 ≤
          (1 - 1 / (2 * η₀)) ^ s * newtonDecrement f x₀)
    (U : ℕ → Matrix (Fin d) (Fin 0) ℝ) (t : ℕ) :
    newtonDecrement f (bqnState upd f M x₀ G₀ U (t + 1)).1 /
      newtonDecrement f (bqnState upd f M x₀ G₀ U t).1 ≤ 1 := by
  have hf := hL.differentiable
  rcases (newtonDecrement_nonneg f (bqnState upd f M x₀ G₀ U t).1).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  rw [div_le_one hpos]
  by_cases hd2 : 2 ≤ d
  · have hU : ∀ s, IsUnit ((U s)ᵀ * U s) := fun s ↦ by
      rw [show (U s)ᵀ * U s = 1 by ext i; exact Fin.elim0 i]; exact isUnit_one
    obtain ⟨hlo, hhi, hlam⟩ := hlin hd2 U hU t
    have hGt_pd := posDef_of_le_bqn (posDef_hessianMatrix hf hμ (h2f _)) hlo
    have hML : M * newtonDecrement f (bqnState upd f M x₀ G₀ U t).1 ≤ 1 / (8 * η₀) := by
      have hpow : (1 - 1 / (2 * η₀)) ^ t ≤ 1 := pow_le_one₀
        (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith)))
        (sub_le_self _ (by positivity))
      have hd_ge : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd2
      have hL0 : M * newtonDecrement f x₀ ≤ 1 / (8 * η₀) := hinit.trans
        ((div_le_div_of_nonneg_left (Real.log_nonneg one_le_two) (by linarith) (by nlinarith)).trans
          (div_le_div_of_nonneg_right (by linarith [Real.log_two_lt_d9]) (by linarith)))
      exact (mul_le_mul_of_nonneg_left
        (hlam.trans (by nlinarith [newtonDecrement_nonneg f x₀])) hSC.nonneg).trans hL0
    have hq := quasiNewton_step_newtonDecrement_le (η := 3 * η₀ / 2) hf h2f hSC hGt_pd
      (by linarith) hlo hhi (hML.trans (by rw [div_le_iff₀ (by linarith)]; linarith))
    have hfac : (1 - 1 / (3 * η₀ / 2)) + M * newtonDecrement f (bqnState upd f M x₀ G₀ U t).1 / 2 +
        (M * newtonDecrement f (bqnState upd f M x₀ G₀ U t).1) ^ 2 / (4 * (3 * η₀ / 2)) ≤ 1 := by
      have hdiv_le : (M * newtonDecrement f (bqnState upd f M x₀ G₀ U t).1) ^ 2 /
          (4 * (3 * η₀ / 2)) ≤ 1 / (384 * η₀) :=
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hSC.nonneg hpos.le) hML 2)
          (by linarith)).trans ((by ring : (1 / (8 * η₀)) ^ 2 / (4 * (3 * η₀ / 2)) =
            1 / (384 * η₀ ^ 3)).trans_le (div_le_div_of_nonneg_left zero_le_one (by positivity)
              (by nlinarith [sq_nonneg (η₀ - 1)])))
      have hsum : 1 / (16 * η₀) + 1 / (384 * η₀) ≤ 1 / (3 * η₀ / 2) := by
        rw [show 1 / (16 * η₀) + 1 / (384 * η₀) = 25 / (384 * η₀) by field_simp; ring,
          show 1 / (3 * η₀ / 2) = 256 / (384 * η₀) by field_simp; ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
      linarith [show (1 / (8 * η₀)) / 2 = 1 / (16 * η₀) by ring]
    change newtonDecrement f (qnNextPoint f (bqnState upd f M x₀ G₀ U t).1
      (bqnState upd f M x₀ G₀ U t).2) ≤ _
    rw [qnNextPoint_def]
    exact hq.trans (((by ring : _ = ((1 - 1 / (3 * η₀ / 2)) +
      M * newtonDecrement f (bqnState upd f M x₀ G₀ U t).1 / 2 +
      (M * newtonDecrement f (bqnState upd f M x₀ G₀ U t).1) ^ 2 / (4 * (3 * η₀ / 2))) *
      newtonDecrement f (bqnState upd f M x₀ G₀ U t).1).trans_le
        ((mul_le_mul_of_nonneg_right hfac hpos.le).trans_eq (one_mul _))))
  · have hd1 : d = 1 := by omega
    subst hd1; let st := bqnState upd f M x₀ G₀ U
    let aseq : ℕ → ℝ := fun s ↦ (st s).2 0 0 / hessianMatrix f (st s).1 0 0
    let lam : ℕ → ℝ := fun s ↦ newtonDecrement f (st s).1
    let rseq : ℕ → ℝ := fun s ↦ localNorm f (st s).1 ((st (s + 1)).1 - (st s).1)
    let Lseq : ℕ → ℝ := fun s ↦ M * lam s; let Rseq : ℕ → ℝ := fun s ↦ M * rseq s
    have hH_pos : ∀ s, 0 < hessianMatrix f (st s).1 0 0 := fun s ↦ by
      have hv : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by simpa using congrFun h 0
      simpa [dotProduct, mulVec] using
        (posDef_hessianMatrix hf hμ (h2f (st s).1)).dotProduct_mulVec_pos hv
    have hmat1 : ∀ A B : Matrix (Fin 1) (Fin 1) ℝ, 0 < A 0 0 → B = (B 0 0 / A 0 0) • A :=
      fun A B hA ↦ by ext i j; fin_cases i; fin_cases j; simp [div_mul_cancel₀ _ hA.ne']
    have hle1 : ∀ {A B : Matrix (Fin 1) (Fin 1) ℝ}, A ≤ B → A 0 0 ≤ B 0 0 := fun h ↦ by
      have hq := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg (fun _ ↦ 1)
      simp only [star_trivial, dotProduct, mulVec, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, one_mul, mul_one, Matrix.sub_apply] at hq; linarith
    have hlo_all : ∀ s, hessianMatrix f (st s).1 ≤ (st s).2 := fun s ↦ by
      induction s with
      | zero => exact hG₀_lo
      | succ s ih =>
        have hG_eq : (st (s + 1)).2 = qnScaledEst f M (st s).1 (st s).2 := by
          simp only [st, bqnState, hupd_zero]
        rw [hG_eq, qnScaledEst_def]
        have hresc := (rescaled_hessian_loewner_bounds hSC
          (div_nonneg ((hH_pos s).le.trans (hle1 ih)) (hH_pos s).le) ih
          (le_of_eq (hmat1 _ _ (hH_pos s))) (x_plus := (st (s + 1)).1)).1
        rwa [localNorm_sub_comm] at hresc
    have ha_ge : ∀ s, 1 ≤ aseq s := fun s ↦ (one_le_div (hH_pos s)).mpr (hle1 (hlo_all s))
    have ha_zero : aseq 0 ≤ η₀ := (div_le_iff₀ (hH_pos 0)).mpr
      (by simpa [st, bqnState, Matrix.smul_apply, smul_eq_mul] using hle1 hG₀_hi)
    have ha_succ : ∀ s, aseq (s + 1) ≤ (1 + Rseq s) ^ 2 * aseq s := fun s ↦ by
      have hresc := (rescaled_hessian_loewner_bounds hSC (by linarith [ha_ge s]) (hlo_all s)
        (le_of_eq (hmat1 _ _ (hH_pos s))) (x_plus := (st (s + 1)).1)).2
      rw [localNorm_sub_comm] at hresc
      have hG_eq : (st (s + 1)).2 = qnScaledEst f M (st s).1 (st s).2 := by
        simp only [st, bqnState, hupd_zero]
      have hhi := hle1 (hG_eq.symm ▸ (qnScaledEst_def f M (st s).1 (st s).2 ▸ hresc))
      simp only [Matrix.smul_apply, smul_eq_mul] at hhi
      exact (div_le_iff₀ (hH_pos (s + 1))).mpr (by linarith)
    have hsmul_clm : ∀ (c : ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ) (u : EuclideanSpace ℝ (Fin 1)),
        toEuclideanCLM (𝕜 := ℝ) (c • A) u = c • toEuclideanCLM (𝕜 := ℝ) A u := fun c A u ↦ by
      ext i; simp [toEuclideanCLM_apply, toLpLin_apply]
    have hone_clm : ∀ u : EuclideanSpace ℝ (Fin 1),
        toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) u = u := fun u ↦ by
      ext i; simp
    have hstep1D : ∀ s, rseq s = lam s / aseq s ∧
        lam (s + 1) ≤ (1 + M * rseq s / 2) * ((1 - 1 / aseq s) * lam s + M * rseq s ^ 2 / 2) := by
      intro s
      have hH_pd := posDef_hessianMatrix hf hμ (h2f (st s).1)
      have ha_pos : 0 < aseq s := by linarith [ha_ge s]
      have hG_smul : (st s).2 = aseq s • hessianMatrix f (st s).1 := hmat1 _ _ (hH_pos s)
      have hGinv : (st s).2⁻¹ = (aseq s)⁻¹ • (hessianMatrix f (st s).1)⁻¹ := by
        have hmul : (st s).2 * ((aseq s)⁻¹ • (hessianMatrix f (st s).1)⁻¹) = 1 := by
          rw [hG_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha_pos.ne',
            one_smul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH_pd.det_pos.ne')]
        simpa only [Matrix.mul_assoc, hmul, Matrix.mul_one, Matrix.one_mul] using
          congrArg (· * ((aseq s)⁻¹ • (hessianMatrix f (st s).1)⁻¹))
            (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
              (posDef_of_le_bqn hH_pd (hlo_all s)).det_pos.ne'))
      obtain ⟨hv_norm, _, hdec⟩ := quasiNewton_step_whitenedInv_bound hf h2f hμ hSC (hlo_all s)
      obtain ⟨_, _, _, _, hSQ, _, _⟩ := cfc_sqrt_inv_identities_bqn hH_pd
      have h1W_norm : ‖toEuclideanCLM (𝕜 := ℝ) (1 - CFC.sqrt (hessianMatrix f (st s).1) *
          (st s).2⁻¹ * CFC.sqrt (hessianMatrix f (st s).1))
          (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (hessianMatrix f (st s).1) *
            (hessianMatrix f (st s).1)⁻¹) (gradient f (st s).1))‖ = (1 - 1 / aseq s) * lam s := by
        rw [hGinv, Matrix.mul_smul, Matrix.smul_mul, hSQ,
          show (1 : Matrix (Fin 1) (Fin 1) ℝ) - (aseq s)⁻¹ • 1 = (1 - (aseq s)⁻¹) • 1 by
            rw [sub_smul, one_smul],
          hsmul_clm, hone_clm, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (ha_ge s))), hv_norm, one_div]
      have hr_eq : rseq s = lam s / aseq s := by
        refine (sq_eq_sq₀ (localNorm_nonneg f _ _)
          (div_nonneg (newtonDecrement_nonneg f _) ha_pos.le)).mp ?_
        have hs_eq : (st (s + 1)).1 - (st s).1 = -(aseq s)⁻¹ •
            toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f (st s).1)⁻¹ (gradient f (st s).1) := by
          change qnNextPoint f (st s).1 (st s).2 - (st s).1 = _
          rw [qnNextPoint_def, hGinv, hsmul_clm]; ext i; simp
        rw [localNorm_def, hs_eq, weightedNorm_smul, abs_neg,
          abs_of_nonneg (inv_nonneg.mpr ha_pos.le), mul_pow,
          sq_weightedNorm_of_posSemidef hH_pd.posSemidef, newtonDecrement_def, div_pow,
          sq_weightedNorm_of_posSemidef hH_pd.inv.posSemidef]
        have hvec : (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f (st s).1)⁻¹
            (gradient f (st s).1)).ofLp ⬝ᵥ (hessianMatrix f (st s).1 *ᵥ
            (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f (st s).1)⁻¹ (gradient f (st s).1)).ofLp) =
            (gradient f (st s).1).ofLp ⬝ᵥ ((hessianMatrix f (st s).1)⁻¹ *ᵥ
              (gradient f (st s).1).ofLp) := by
          simp only [toEuclideanCLM_apply, toLpLin_apply]
          rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH_pd.det_pos.ne'),
            one_mulVec, dotProduct_comm]
        rw [hvec]; ring
      rw [h1W_norm] at hdec; exact ⟨hr_eq, hdec⟩
    have hinv := d1_k0_rescaled_invariant hη₀ (Lseq := Lseq) (Rseq := Rseq) (aseq := aseq)
      (fun s ↦ mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _))
      (fun s ↦ by dsimp [Rseq, Lseq]; rw [(hstep1D s).1]; ring) ha_ge ha_zero ha_succ
      (fun s ↦ (mul_le_mul_of_nonneg_left (hstep1D s).2 hSC.nonneg).trans_eq
        (by dsimp [Lseq, Rseq]; ring)) (by simpa [Lseq, lam, st, bqnState] using hinit)
    have hLt_le : M * lam t ≤ 1 / 5 := (hinv t).2.2.trans (hinit.trans
      (by rw [Nat.cast_one, mul_one, div_le_iff₀ (by linarith)]; linarith [Real.log_two_lt_d9]))
    have hMr_le : M * rseq t ≤ 1 / 5 := by
      rw [(hstep1D t).1, show M * (lam t / aseq t) = (M * lam t) / aseq t by ring]
      exact (div_le_self (mul_nonneg hSC.nonneg hpos.le) (ha_ge t)).trans hLt_le
    have hMr_nn : 0 ≤ M * rseq t := mul_nonneg hSC.nonneg (localNorm_nonneg f _ _)
    have hat_pos : 0 < aseq t := by linarith [ha_ge t]
    have halg : (1 + M * rseq t / 2) * ((1 - 1 / aseq t) * lam t + M * rseq t ^ 2 / 2) =
        lam t * (1 - (1 - M * lam t / 2 - (M * rseq t) ^ 2 / 4) / aseq t) := by
      rw [(hstep1D t).1]; field_simp [hat_pos.ne']; ring
    have h1_sub : 0 ≤ (1 - M * lam t / 2 - (M * rseq t) ^ 2 / 4) / aseq t :=
      div_nonneg (by nlinarith) hat_pos.le
    exact (hstep1D t).2.trans (halg.trans_le (by nlinarith))

/-- Degenerate `k = 0` convergence bound for randomized block BFGS (`1 ≤ d`, all `t : ℕ`). -/
theorem integral_div_newtonDecrement_randBlockBFGSIter_le_of_zero {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hd : 1 ≤ d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log 2 / (4 * η₀ * (d : ℝ)))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀) (t : ℕ) :
    ∫ U, newtonDecrement f (randBlockBFGSIter f M x₀ G₀ U (t + 1)) /
          newtonDecrement f (randBlockBFGSIter f M x₀ G₀ U t)
      ∂(stdGaussianSeqMeasure d 0) ≤
      2 * (d : ℝ) * η₀ * (1 - (0 : ℝ) / ((d : ℝ) * condNumber L μ)) ^ t := by
  refine (integral_mono (integrable_div_newtonDecrement_randBlockBFGSIter h2f hL hμ hSC
      (Nat.zero_le d) hη₀ hinit hG₀_lo hG₀_hi t) (integrable_const (1 : ℝ)) fun U ↦ ?_).trans
    (by simp only [integral_const, probReal_univ, one_smul, zero_div, sub_zero, one_pow, mul_one]
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; nlinarith)
  simp only [randBlockBFGSIter_def, ← bqnState_eq_randBlockBFGSState]
  exact div_newtonDecrement_bqn_le_one_of_zero blockBFGSUpdate_zero_cols h2f hL hμ hSC hd hη₀
    hinit hG₀_lo hG₀_hi
    (fun hd2 U hU s ↦ by
      simpa only [randBlockBFGSIter_def, randBlockBFGSEst_def, bqnState_eq_randBlockBFGSState] using
        randBlockBFGS_linear_convergence hL.differentiable h2f hμ hSC hη₀
          (init_bfgs_implies_linear hd2 hη₀ hinit) hG₀_lo hG₀_hi hU s) U t

/-- Degenerate `k = 0` convergence bound for randomized block DFP (`1 ≤ d`, all `t : ℕ`). -/
theorem integral_div_newtonDecrement_randBlockDFPIter_le_of_zero {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hd : 1 ≤ d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log 2 / (4 * η₀ * (d : ℝ)))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀) (t : ℕ) :
    ∫ U, newtonDecrement f (randBlockDFPIter f M x₀ G₀ U (t + 1)) /
          newtonDecrement f (randBlockDFPIter f M x₀ G₀ U t)
      ∂(stdGaussianSeqMeasure d 0) ≤
      2 * (d : ℝ) * η₀ * (1 - (0 : ℝ) / ((d : ℝ) * condNumber L μ)) ^ t := by
  refine (integral_mono (integrable_div_newtonDecrement_randBlockDFPIter h2f hL hμ hSC
      (Nat.zero_le d) hη₀ hinit hG₀_lo hG₀_hi t) (integrable_const (1 : ℝ)) fun U ↦ ?_).trans
    (by simp only [integral_const, probReal_univ, one_smul, zero_div, sub_zero, one_pow, mul_one]
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; nlinarith)
  simp only [randBlockDFPIter_def, ← bqnState_eq_randBlockDFPState]
  exact div_newtonDecrement_bqn_le_one_of_zero blockDFPUpdate_zero_cols h2f hL hμ hSC hd hη₀
    hinit hG₀_lo hG₀_hi
    (fun hd2 U hU s ↦ by
      simpa only [randBlockDFPIter_def, randBlockDFPEst_def, bqnState_eq_randBlockDFPState] using
        randBlockDFP_linear_convergence hL.differentiable h2f hμ hSC hη₀
          (init_bfgs_implies_linear hd2 hη₀ hinit) hG₀_lo hG₀_hi hU s) U t

/-! ### 4. Pathwise Two-Step `W_inv` and `ρ` Bounds for Generic Block QN Updates -/

private def bqnStepAseq {d k : ℕ}
    (upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M η₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) : ℕ → ℝ
  | 0 => η₀
  | t + 1 =>
    let p := bqnState upd f M x₀ G₀ U t
    (1 + M * localNorm f p.1 (qnNextPoint f p.1 p.2 - p.1)) ^ 2 * bqnStepAseq upd f M η₀ x₀ G₀ U t

/-- Pathwise exponential step-sum bound `exp (2 ∑_{j<T} R_j) ≤ bfgsWInv d η₀` and geometric
Newton-decrement bound `M λ(x_t) ≤ bfgsL0 d η₀ * bfgsRho d η₀ ^ t` for a generic block
quasi-Newton update preserving the Loewner sandwich. -/
theorem bqn_pathwise_W_rho_bounds {d k : ℕ}
    {upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hupd_loewner : ∀ {G A : Matrix (Fin d) (Fin d) ℝ} {η : ℝ} {V : Matrix (Fin d) (Fin k) ℝ},
      A.PosDef → G.PosDef → 1 ≤ η → A ≤ G → G ≤ η • A → IsUnit (Vᵀ * V) →
      A ≤ upd G A V ∧ upd G A V ≤ η • A)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hd : 2 ≤ d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log 2 / (4 * η₀ * (d : ℝ)))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    {U : ℕ → Matrix (Fin d) (Fin k) ℝ} (hU : ∀ s, IsUnit ((U s)ᵀ * U s))
    (hlin : ∀ s : ℕ, hessianMatrix f (bqnState upd f M x₀ G₀ U s).1 ≤
      (bqnState upd f M x₀ G₀ U s).2 ∧
      (bqnState upd f M x₀ G₀ U s).2 ≤
        (3 * η₀ / 2) • hessianMatrix f (bqnState upd f M x₀ G₀ U s).1 ∧
      newtonDecrement f (bqnState upd f M x₀ G₀ U s).1 ≤
        (1 - 1 / (2 * η₀)) ^ s * newtonDecrement f x₀) :
    let st := bqnState upd f M x₀ G₀ U
    let Rseq := fun j ↦ M * localNorm f (st j).1 ((st (j + 1)).1 - (st j).1)
    let Lseq := fun j ↦ M * newtonDecrement f (st j).1
    ∀ T t : ℕ, Real.exp (2 * ∑ j ∈ Finset.range T, Rseq j) ≤ bfgsWInv d η₀ ∧
      Lseq t ≤ bfgsL0 d η₀ * bfgsRho d η₀ ^ t := by
  intro st Rseq Lseq; have hf := hL.differentiable
  let aseq := bqnStepAseq upd f M η₀ x₀ G₀ U
  let bseq : ℕ → ℝ := fun t ↦
    let lam := newtonDecrement f (st t).1
    let r := localNorm f (st t).1 ((st (t + 1)).1 - (st t).1)
    M * (if lam = 0 then 0 else r ^ 2 / lam - lam / aseq t ^ 2)
  have hL_nn : ∀ t, 0 ≤ Lseq t := fun t ↦ mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _)
  have hR_nn : ∀ t, 0 ≤ Rseq t := fun t ↦ mul_nonneg hSC.nonneg (localNorm_nonneg f _ _)
  have ha_lo : ∀ t, η₀ ≤ aseq t := fun t ↦ by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      have h0 : 0 ≤ M * localNorm f (st t).1 (qnNextPoint f (st t).1 (st t).2 - (st t).1) := hR_nn t
      exact ih.trans (le_mul_of_one_le_left (by linarith) (by nlinarith))
  have ha_hi : ∀ t, aseq t ≤ η₀ * Real.exp (2 * ∑ j ∈ Finset.range t, Rseq j) := fun t ↦ by
    induction t with
    | zero => simp [aseq, bqnStepAseq]
    | succ t ih =>
      have h1e : 1 + Rseq t ≤ Real.exp (Rseq t) := by linarith [Real.add_one_le_exp (Rseq t)]
      have hsq : (1 + Rseq t) ^ 2 ≤ Real.exp (2 * Rseq t) :=
        (pow_le_pow_left₀ (by linarith [hR_nn t]) h1e 2).trans_eq
          (by rw [← Real.exp_nat_mul]; ring_nf)
      calc (1 + Rseq t) ^ 2 * aseq t
          ≤ Real.exp (2 * Rseq t) * (η₀ * Real.exp (2 * ∑ j ∈ Finset.range t, Rseq j)) :=
            mul_le_mul hsq ih (by linarith [ha_lo t]) (Real.exp_nonneg _)
        _ = η₀ * Real.exp (2 * ∑ j ∈ Finset.range (t + 1), Rseq j) := by
            rw [Finset.sum_range_succ, mul_add, Real.exp_add]; ring
  have hsand : ∀ t, hessianMatrix f (st t).1 ≤ (st t).2 ∧
      (st t).2 ≤ aseq t • hessianMatrix f (st t).1 := fun t ↦ by
    induction t with
    | zero => exact ⟨hG₀_lo, hG₀_hi⟩
    | succ t ih =>
      have hHn_pd := posDef_hessianMatrix hf hμ (h2f (st (t + 1)).1)
      have hresc := rescaled_hessian_loewner_bounds hSC (by linarith [ha_lo t]) ih.1 ih.2
        (x_plus := (st (t + 1)).1)
      rw [localNorm_sub_comm] at hresc
      have hGt_lo : hessianMatrix f (st (t + 1)).1 ≤ qnScaledEst f M (st t).1 (st t).2 := by
        rw [qnScaledEst_def]; exact hresc.1
      have hGt_hi : qnScaledEst f M (st t).1 (st t).2 ≤
          aseq (t + 1) • hessianMatrix f (st (t + 1)).1 := by
        rw [qnScaledEst_def, show aseq (t + 1) = aseq t * (1 + Rseq t) ^ 2 by
          change (1 + Rseq t) ^ 2 * aseq t = _; ring]; exact hresc.2
      exact hupd_loewner hHn_pd (posDef_of_le_bqn hHn_pd hGt_lo) (hη₀.trans (ha_lo (t + 1)))
        hGt_lo hGt_hi (hU t)
  have hL0 : Lseq 0 ≤ bfgsL0 d η₀ := by rw [bfgsL0_def, mul_right_comm]; exact hinit
  have hL_geo : ∀ t, Lseq t ≤ Lseq 0 * (1 - 1 / (2 * η₀)) ^ t := fun t ↦
    (mul_le_mul_of_nonneg_left (hlin t).2.2 hSC.nonneg).trans_eq
      (by dsimp [Lseq, st, bqnState]; ring)
  have hstep_all : ∀ t, Rseq t ≤ Lseq t ∧ 0 ≤ bseq t ∧
      Rseq t ≤ Lseq t / aseq t + √(Lseq t * bseq t) ∧
      Lseq (t + 1) ≤ (1 + Rseq t / 2) *
        ((1 - 1 / aseq t) * Lseq t - (aseq t / (2 * (aseq t + 1))) * bseq t + Rseq t ^ 2 / 2) ∧
      Lseq (t + 1) ≤ (1 + Lseq t / 2) * (1 - (1 - Lseq t / 2) / aseq t) * Lseq t := fun t ↦ by
    obtain ⟨hlo, hhi⟩ := hsand t; have ha_t_ge : 1 ≤ aseq t := hη₀.trans (ha_lo t)
    have href := quasiNewton_step_refined_bounds hf h2f hμ hSC ha_t_ge hlo hhi
    have hx1 : (st (t + 1)).1 = qnNextPoint f (st t).1 (st t).2 := rfl
    have hRL : Rseq t ≤ Lseq t := mul_le_mul_of_nonneg_left href.1.2 hSC.nonneg
    have hsqrt := sqrt_eta_diff_le ha_t_ge (localNorm_nonneg f _ _) href.1.1 href.1.2
    have hb_nn : 0 ≤ bseq t := mul_nonneg hSC.nonneg hsqrt.1
    have hR_ub : Rseq t ≤ Lseq t / aseq t + √(Lseq t * bseq t) := by
      let lam := newtonDecrement f (st t).1
      let r := localNorm f (st t).1 (qnNextPoint f (st t).1 (st t).2 - (st t).1)
      let B0 := if lam = 0 then 0 else r ^ 2 / lam - lam / aseq t ^ 2
      have h1 := mul_le_mul_of_nonneg_left hsqrt.2.1 hSC.nonneg
      have hmul_sq : M * √(lam * B0) = √(Lseq t * bseq t) :=
        calc M * √(lam * B0) = √(M ^ 2) * √(lam * B0) := by rw [Real.sqrt_sq hSC.nonneg]
          _ = √(M ^ 2 * (lam * B0)) := (Real.sqrt_mul (sq_nonneg M) (lam * B0)).symm
          _ = √(Lseq t * bseq t) := by congr 1; dsimp [Lseq, bseq, lam, B0, r]; rw [hx1]; ring
      change M * r ≤ M * (lam / aseq t + √(lam * B0)) at h1
      rw [mul_add, hmul_sq,
        show M * (lam / aseq t) = Lseq t / aseq t by dsimp [Lseq, lam]; ring] at h1
      exact h1
    have hL_step1 : Lseq (t + 1) ≤ (1 + Rseq t / 2) *
        ((1 - 1 / aseq t) * Lseq t - (aseq t / (2 * (aseq t + 1))) * bseq t + Rseq t ^ 2 / 2) :=
      (mul_le_mul_of_nonneg_left (href.2.trans (mul_le_mul_of_nonneg_left
        (add_le_add hsqrt.2.2 le_rfl)
        (add_nonneg zero_le_one (div_nonneg (hR_nn t) zero_le_two)))) hSC.nonneg).trans_eq
        (by dsimp [Lseq, Rseq, bseq]; rw [hx1]; ring)
    have hL_step2 : Lseq (t + 1) ≤ (1 + Lseq t / 2) * (1 - (1 - Lseq t / 2) / aseq t) * Lseq t := by
      have hM2 : M * newtonDecrement f (st t).1 ≤ 2 := by
        have hpow : (1 - 1 / (2 * η₀)) ^ t ≤ 1 := pow_le_one₀
          (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith)))
          (sub_le_self _ (by positivity))
        have hlt : Lseq t ≤ bfgsL0 d η₀ :=
          (hL_geo t).trans ((mul_le_mul_of_nonneg_left hpow (hL_nn 0)).trans (by linarith))
        have h2 : Real.log 2 / (8 * η₀) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; linarith [Real.log_two_lt_d9]
        exact hlt.trans ((bfgsL0_le hd hη₀).trans h2)
      have hq := quasiNewton_step_newtonDecrement_le hf h2f hSC
        (posDef_of_le_bqn (posDef_hessianMatrix hf hμ (h2f (st t).1)) hlo) ha_t_ge hlo hhi hM2
      have hmul := mul_le_mul_of_nonneg_left hq hSC.nonneg
      rw [← qnNextPoint_def] at hmul
      exact hmul.trans_eq (by
        have ha_ne : aseq t ≠ 0 := by linarith
        dsimp [Lseq]; field_simp [ha_ne]; ring)
    exact ⟨hRL, hb_nn, hR_ub, hL_step1, hL_step2⟩
  have hmain := bfgs_pathwise_W_rho_bound hd hη₀ hL_nn hR_nn (fun t ↦ (hstep_all t).2.1)
    (fun t ↦ (hstep_all t).1) hL0 ha_lo ha_hi hL_geo (fun t ↦ (hstep_all t).2.2.1)
    (fun t ↦ (hstep_all t).2.2.2.1) (fun t ↦ (hstep_all t).2.2.2.2)
  intro T t
  exact ⟨(hmain T t).2.1, (hmain T t).2.2.trans (mul_le_mul_of_nonneg_right hL0
    (pow_nonneg (bfgsRho_pos hd hη₀).le t))⟩

end Papers.arxiv_2303_16188
