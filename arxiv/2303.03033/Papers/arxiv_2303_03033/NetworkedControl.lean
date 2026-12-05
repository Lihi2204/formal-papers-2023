module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessia Ferraro, Vito Antonio Nardi,
   Valerio Scordamaglia, "Mathematical model of a remotely controlled skid-slip tracked mobile
   robot", arXiv:2303.03033 (v1), https://arxiv.org/abs/2303.03033v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2303_03033.Linearization

/-!
# Networked Control System Discretization and Norm-Bounded LFT Uncertainty Embedding

This module formalizes Subsection 1.1 of Ferraro, Nardi, and Scordamaglia
(`arXiv:2303.03033v1`), covering:

1. Loop communication delay aggregation `τ = τ^{SC} + τ^{CA} + τ^C`.
2. Exact zero-order-hold discretization of the continuous-time tracking error ODE across a
   sampling period `[t_k, t_{k+1}]` with a single actuation update instant `t^1 ∈ [t_k, t_{k+1}]`
   (, , , Figure ).
3. Augmented lifted state-space representation `\tilde{ξ}_k = [e_k^T, δu_{k-1}^T]^T`.
4. Exact Linear Fractional Transformation (LFT) norm-bounded uncertainty embedding with induced
Euclidean `L^2` operator norm
   bound `‖Δ_k‖ < 1`, both for general LTI systems `(A, B, B_D)` and specialized to the
   linearized skid-slip tracked mobile robot.

## Main declarations

- `Papers.arxiv_2303_03033.totalDelay`: Total network loop delay `τ^{SC} + τ^{CA} + τ^C`.
- `Papers.arxiv_2303_03033.ActuationWindow`: Single-update actuation delay window
  `τ_k = t^1 - t_k ∈ [τ_min, τ_max]` within `[t_k, t_k + T_s]`.
- `Papers.arxiv_2303_03033.variation_of_constants_const_input`: Exact variation-of-constants
  solution of `ė(t) = A e(t) + v` on `[a, b]`.
- `Papers.arxiv_2303_03033.discretization_post_update`,
  `discretization_pre_update`, `discretization_recombined`: Exact discrete-time error dynamics.
- `Papers.arxiv_2303_03033.liftedState`, `liftedStateMatrix`, `liftedInputMatrix`,
  `liftedDisturbanceMatrix`, `lifted_system_step`: Lifted state-space representation.
- `Papers.arxiv_2303_03033.lftStateMatrix`, `lftInputMatrix`, `lftDisturbanceMatrix`,
  `lftPerturbationInputMatrix`, `lftPerturbationOutputStateMatrix`,
  `lftPerturbationOutputInputMatrix`, `lftDeltaBlock`, `lftDeltaBlock_norm_lt_one`,
  `lft_embedding_exact`, `robot_ncs_lft_embedding`: Norm-bounded LFT uncertainty embedding.

## Source correspondence

- `Robot_model.tex`, Subsection 1.1,
  equations , , ,
  , , , , ,
  and , with Figure  (`NCS2_img2.png`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_03033

open Matrix intervalIntegral

section L2NormHelpers

open scoped Matrix.Norms.L2Operator

private noncomputable def l2OpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : ℝ :=
  ‖M‖

private lemma continuous_l2OpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    Continuous (l2OpNorm (m := m) (n := n)) := by
  let idMap : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ := LinearMap.id
  exact continuous_norm.comp idMap.continuous_of_finiteDimensional

private lemma l2OpNorm_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (c : ℝ) (M : Matrix m n ℝ) :
    l2OpNorm (c • M) = |c| * l2OpNorm M := by
  simp [l2OpNorm, norm_smul]

end L2NormHelpers

open scoped Matrix.Norms.Operator

/-- Total communication and computation delay in the networked control loop
(, line 294): `τ = τ^{SC} + τ^{CA} + τ^C`. -/
def totalDelay (τ_SC τ_CA τ_C : ℝ) : ℝ :=
  τ_SC + τ_CA + τ_C

@[simp]
lemma totalDelay_def (τ_SC τ_CA τ_C : ℝ) :
    totalDelay τ_SC τ_CA τ_C = τ_SC + τ_CA + τ_C := by
  simp [totalDelay]

/-- Single-update actuation timing window within `[t_k, t_k + T_s]`: the new control input
arrives at `t^1 = t_k + τ_k` with `τ_k ∈ [τ_min, τ_max]` (Figure , line 297). -/
def ActuationWindow (τ_min τ_max t_k t_1 : ℝ) : Prop :=
  t_1 - t_k ∈ Set.Icc τ_min τ_max

lemma ActuationWindow.sub_left_nonneg {τ_min τ_max t_k t_1 : ℝ}
    (hτ_min : 0 ≤ τ_min) (h : ActuationWindow τ_min τ_max t_k t_1) : 0 ≤ t_1 - t_k :=
  hτ_min.trans h.1

lemma ActuationWindow.sub_right_nonneg {T_s τ_min τ_max t_k t_1 : ℝ}
    (hτ_max : τ_max ≤ T_s) (h : ActuationWindow τ_min τ_max t_k t_1) : 0 ≤ (t_k + T_s) - t_1 := by
  have h1 : t_1 - t_k ≤ T_s := h.2.trans hτ_max
  linarith

/-- Remaining holding duration `η_k = t_{k+1} - t^1` satisfies
`T_s - τ_max ≤ t_{k+1} - t^1 ≤ T_s - τ_min` (line 297). -/
theorem ActuationWindow.eta_mem {T_s τ_min τ_max t_k t_1 : ℝ}
    (h : ActuationWindow τ_min τ_max t_k t_1) :
    (t_k + T_s) - t_1 ∈ Set.Icc (T_s - τ_max) (T_s - τ_min) := by
  rcases h with ⟨hlo, hhi⟩
  constructor <;> linarith

private noncomputable def entryCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma entryCLM_apply {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n)
    (M : Matrix m n ℝ) :
    entryCLM i j M = M i j := rfl

private noncomputable def rightMulVecCLM {m n : Type*} [Fintype m] [Fintype n] (v : n → ℝ) :
    Matrix m n ℝ →L[ℝ] (m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M₁ M₂ ↦ add_mulVec M₁ M₂ v
      map_smul' := fun c M ↦ smul_mulVec c M v }

private lemma rightMulVecCLM_apply {m n : Type*} [Fintype m] [Fintype n] (v : n → ℝ)
    (M : Matrix m n ℝ) :
    rightMulVecCLM v M = M *ᵥ v := rfl

private noncomputable def leftMulCLM {m n p : Type*} [Fintype n] [Fintype p]
    (L : Matrix m n ℝ) : Matrix n p ℝ →L[ℝ] Matrix m p ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ L * M
      map_add' := fun M₁ M₂ ↦ Matrix.mul_add L M₁ M₂
      map_smul' := fun c M ↦ Matrix.mul_smul L c M }

private lemma leftMulCLM_apply {m n p : Type*} [Fintype n] [Fintype p]
    (L : Matrix m n ℝ) (M : Matrix n p ℝ) :
    leftMulCLM L M = L * M := rfl

private noncomputable def rightMulCLM {m n p : Type*} [Fintype m] [Fintype n]
    (R : Matrix n p ℝ) : Matrix m n ℝ →L[ℝ] Matrix m p ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M * R
      map_add' := fun M₁ M₂ ↦ Matrix.add_mul M₁ M₂ R
      map_smul' := fun c M ↦ Matrix.smul_mul c M R }

private lemma rightMulCLM_apply {m n p : Type*} [Fintype m] [Fintype n]
    (R : Matrix n p ℝ) (M : Matrix m n ℝ) :
    rightMulCLM R M = M * R := rfl

private lemma continuous_exp_smul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Continuous (fun σ : ℝ ↦ NormedSpace.exp (σ • A)) := by
  have h1 : Continuous (fun σ : ℝ ↦ σ • A) := continuous_id.smul continuous_const
  exact NormedSpace.exp_continuous.comp h1

/-- Exact variation-of-constants solution for a constant-input linear matrix ODE
`ė(t) = A e(t) + v` on `[a, b]` (`a ≤ b`):
`e(b) = exp((b - a) • A) *ᵥ e(a) + (∫_0^{b - a} exp(σ • A) dσ) *ᵥ v`. -/
theorem variation_of_constants_const_input {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (v : n → ℝ) {e : ℝ → n → ℝ} {a b : ℝ} (hab : a ≤ b)
    (he_cont : ContinuousOn e (Set.Icc a b))
    (he_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt e (A *ᵥ e t + v) t) :
    e b = NormedSpace.exp ((b - a) • A) *ᵥ e a +
      (∫ σ in (0 : ℝ)..(b - a), NormedSpace.exp (σ • A)) *ᵥ v := by
  let g : ℝ → n → ℝ := fun s ↦ NormedSpace.exp ((b - s) • A) *ᵥ e s
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    simp only [g, Matrix.mulVec, dotProduct]
    have hsum_cont : ∀ S : Finset n,
        ContinuousOn (fun s : ℝ ↦ ∑ j ∈ S, NormedSpace.exp ((b - s) • A) i j * e s j)
          (Set.Icc a b) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert j S hj ih =>
        simp only [Finset.sum_insert hj]
        have hexp : Continuous (fun s : ℝ ↦ NormedSpace.exp ((b - s) • A) i j) :=
          (entryCLM i j).continuous.comp
            ((continuous_exp_smul A).comp (continuous_const.sub continuous_id))
        exact (hexp.continuousOn.mul ((continuous_apply j).comp_continuousOn he_cont)).add ih
    exact hsum_cont Finset.univ
  have hg_deriv : ∀ s ∈ Set.Ioo a b,
      HasDerivAt g (NormedSpace.exp ((b - s) • A) *ᵥ v) s := by
    intro s hs
    have hexp_mat := (hasDerivAt_exp_smul_const A (b - s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s b).sub (hasDerivAt_id s))
    have he_coord := hasDerivAt_pi.mp (he_deriv s hs)
    rw [hasDerivAt_pi]
    intro i
    have hsum : HasDerivAt
        (fun u : ℝ ↦ ∑ j : n, NormedSpace.exp ((b - u) • A) i j * e u j)
        (∑ j : n,
          (((0 - 1 : ℝ) • (NormedSpace.exp ((b - s) • A) * A)) i j * e s j +
            NormedSpace.exp ((b - s) • A) i j * (A *ᵥ e s + v) j)) s := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hij := (entryCLM i j).hasFDerivAt.comp_hasDerivAt s hexp_mat
      exact hij.mul (he_coord j)
    convert hsum using 1
    · rfl
    · simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
        Pi.add_apply, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, zero_sub, neg_mul, mul_assoc,
        Finset.sum_neg_distrib]
      ring
  have hg_int : IntervalIntegrable
      (fun s : ℝ ↦ NormedSpace.exp ((b - s) • A) *ᵥ v) MeasureTheory.volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    exact (rightMulVecCLM v).continuous.comp
      ((continuous_exp_smul A).comp (continuous_const.sub continuous_id))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hg_cont hg_deriv hg_int
  have hgb : g b = e b := by
    simp [g, NormedSpace.exp_zero]
  have hga : g a = NormedSpace.exp ((b - a) • A) *ᵥ e a := rfl
  have hint_comm : (∫ s in a..b, NormedSpace.exp ((b - s) • A) *ᵥ v) =
      (∫ s in a..b, NormedSpace.exp ((b - s) • A)) *ᵥ v := by
    have hcomm := (rightMulVecCLM v).intervalIntegral_comp_comm
      (((continuous_exp_smul A).comp
        ((continuous_const (y := b)).sub continuous_id)).intervalIntegrable
        (μ := MeasureTheory.volume) a b)
    exact hcomm
  have hint_shift : (∫ s in a..b, NormedSpace.exp ((b - s) • A)) =
      ∫ σ in (0 : ℝ)..(b - a), NormedSpace.exp (σ • A) := by
    simpa using intervalIntegral.integral_comp_sub_left (fun σ ↦ NormedSpace.exp (σ • A)) b
      (a := a) (b := b)
  rw [hgb, hga, hint_comm, hint_shift, eq_sub_iff_add_eq, add_comm] at hftc
  exact hftc.symm

/-- Post-update subinterval discretization on `[t^1, t_{k+1}]` (, line 307):
`e(t_{k+1}) = exp(A(t_{k+1} - t^1)) e(t^1) + ∫_0^{t_{k+1}-t^1} exp(Aσ) dσ B δu(t_k) + ...`. -/
theorem discretization_post_update {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (B_D : Matrix n p ℝ)
    {e : ℝ → n → ℝ} (δu_k : m → ℝ) (d_k : p → ℝ) {t_1 t_next : ℝ} (ht : t_1 ≤ t_next)
    (he_cont : ContinuousOn e (Set.Icc t_1 t_next))
    (he_deriv : ∀ t ∈ Set.Ioo t_1 t_next, HasDerivAt e (A *ᵥ e t + B *ᵥ δu_k + B_D *ᵥ d_k) t) :
    e t_next =
      NormedSpace.exp ((t_next - t_1) • A) *ᵥ e t_1 +
        ((∫ σ in (0 : ℝ)..(t_next - t_1), NormedSpace.exp (σ • A)) * B) *ᵥ δu_k +
        ((∫ σ in (0 : ℝ)..(t_next - t_1), NormedSpace.exp (σ • A)) * B_D) *ᵥ d_k := by
  have he_deriv' : ∀ t ∈ Set.Ioo t_1 t_next,
      HasDerivAt e (A *ᵥ e t + (B *ᵥ δu_k + B_D *ᵥ d_k)) t := by
    intro t ht'
    simpa [add_assoc] using he_deriv t ht'
  have hvoc := variation_of_constants_const_input A (B *ᵥ δu_k + B_D *ᵥ d_k) ht he_cont he_deriv'
  rw [hvoc, mulVec_add, mulVec_mulVec, mulVec_mulVec, add_assoc]

/-- Pre-update subinterval discretization on `[t_k, t^1]` (, line 313):
`e(t^1) = exp(A(t^1 - t_k)) e(t_k) + ∫_0^{t^1-t_k} exp(Aσ) dσ B δu(t_{k-1}) + ...`. -/
theorem discretization_pre_update {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (B_D : Matrix n p ℝ)
    {e : ℝ → n → ℝ} (δu_prev : m → ℝ) (d_k : p → ℝ) {t_k t_1 : ℝ} (ht : t_k ≤ t_1)
    (he_cont : ContinuousOn e (Set.Icc t_k t_1))
    (he_deriv : ∀ t ∈ Set.Ioo t_k t_1, HasDerivAt e (A *ᵥ e t + B *ᵥ δu_prev + B_D *ᵥ d_k) t) :
    e t_1 =
      NormedSpace.exp ((t_1 - t_k) • A) *ᵥ e t_k +
        ((∫ σ in (0 : ℝ)..(t_1 - t_k), NormedSpace.exp (σ • A)) * B) *ᵥ δu_prev +
        ((∫ σ in (0 : ℝ)..(t_1 - t_k), NormedSpace.exp (σ • A)) * B_D) *ᵥ d_k :=
  discretization_post_update A B B_D δu_prev d_k ht he_cont he_deriv

private lemma exp_smul_add {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute ((Commute.refl A).smul_left s |>.smul_right t)

private lemma exp_mul_integral_exp {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (η d : ℝ) :
    NormedSpace.exp (η • A) * (∫ σ in (0 : ℝ)..d, NormedSpace.exp (σ • A)) =
      ∫ σ in η..(η + d), NormedSpace.exp (σ • A) := by
  have hcomm := (leftMulCLM (NormedSpace.exp (η • A))).intervalIntegral_comp_comm
    ((continuous_exp_smul A).intervalIntegrable (μ := MeasureTheory.volume) 0 d)
  change (∫ σ in (0 : ℝ)..d, NormedSpace.exp (η • A) * NormedSpace.exp (σ • A)) =
    NormedSpace.exp (η • A) * ∫ σ in (0 : ℝ)..d, NormedSpace.exp (σ • A) at hcomm
  simp only [← exp_smul_add] at hcomm
  rw [← hcomm]
  have hshift := intervalIntegral.integral_comp_add_left (fun σ ↦ NormedSpace.exp (σ • A)) η
    (a := (0 : ℝ)) (b := d)
  rw [add_zero] at hshift
  exact hshift

/-- Recombined exact sampling-period discretization (, lines 320–321) over
`[t_k, t_{k+1}]` with `t_{k+1} = t_k + T_s` and single actuation update `t^1 ∈ [t_k, t_{k+1}]`:
`e(t_{k+1}) = exp(A T_s) e(t_k) + ∫_0^{t_{k+1}-t^1} exp(Aσ) dσ B δu(t_k) +`
`  ∫_{t_{k+1}-t^1}^{T_s} exp(Aσ) dσ B δu(t_{k-1}) + ∫_0^{T_s} exp(Aσ) dσ B_D d(t_k)`. -/
theorem discretization_recombined {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (B_D : Matrix n p ℝ)
    {e : ℝ → n → ℝ} (δu_prev δu_k : m → ℝ) (d_k : p → ℝ)
    {T_s t_k t_1 : ℝ} (ht_lo : t_k ≤ t_1) (ht_hi : t_1 ≤ t_k + T_s)
    (he_pre_cont : ContinuousOn e (Set.Icc t_k t_1))
    (he_pre_deriv : ∀ t ∈ Set.Ioo t_k t_1, HasDerivAt e (A *ᵥ e t + B *ᵥ δu_prev + B_D *ᵥ d_k) t)
    (he_post_cont : ContinuousOn e (Set.Icc t_1 (t_k + T_s)))
    (he_post_deriv : ∀ t ∈ Set.Ioo t_1 (t_k + T_s),
      HasDerivAt e (A *ᵥ e t + B *ᵥ δu_k + B_D *ᵥ d_k) t) :
    let t_next := t_k + T_s
    e t_next =
      NormedSpace.exp (T_s • A) *ᵥ e t_k +
        ((∫ σ in (0 : ℝ)..(t_next - t_1), NormedSpace.exp (σ • A)) * B) *ᵥ δu_k +
        ((∫ σ in (t_next - t_1)..T_s, NormedSpace.exp (σ • A)) * B) *ᵥ δu_prev +
        ((∫ σ in (0 : ℝ)..T_s, NormedSpace.exp (σ • A)) * B_D) *ᵥ d_k := by
  intro t_next
  have hpost := discretization_post_update A B B_D δu_k d_k ht_hi he_post_cont he_post_deriv
  have hpre := discretization_pre_update A B B_D δu_prev d_k ht_lo he_pre_cont he_pre_deriv
  have hsum_t : (t_next - t_1) + (t_1 - t_k) = T_s := by
    simp only [t_next]
    ring
  have hexp_prod :
      NormedSpace.exp ((t_next - t_1) • A) * NormedSpace.exp ((t_1 - t_k) • A) =
        NormedSpace.exp (T_s • A) := by
    rw [← exp_smul_add, hsum_t]
  have hint_shift :
      NormedSpace.exp ((t_next - t_1) • A) *
          (∫ σ in (0 : ℝ)..(t_1 - t_k), NormedSpace.exp (σ • A)) =
        ∫ σ in (t_next - t_1)..T_s, NormedSpace.exp (σ • A) := by
    rw [exp_mul_integral_exp, hsum_t]
  have hint_adj :
      (∫ σ in (0 : ℝ)..(t_next - t_1), NormedSpace.exp (σ • A)) +
          (∫ σ in (t_next - t_1)..T_s, NormedSpace.exp (σ • A)) =
        ∫ σ in (0 : ℝ)..T_s, NormedSpace.exp (σ • A) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((continuous_exp_smul A).intervalIntegrable (μ := MeasureTheory.volume) 0 (t_next - t_1))
      ((continuous_exp_smul A).intervalIntegrable (μ := MeasureTheory.volume) (t_next - t_1) T_s)
  dsimp only [t_next] at hexp_prod hint_shift hint_adj ⊢
  simp only [hpost, hpre, mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc, hexp_prod, hint_shift]
  have hd_comb :
      (((∫ σ in (0 : ℝ)..(t_k + T_s - t_1), NormedSpace.exp (σ • A)) * B_D) *ᵥ d_k) +
        (((∫ σ in (t_k + T_s - t_1)..T_s, NormedSpace.exp (σ • A)) * B_D) *ᵥ d_k) =
      ((∫ σ in (0 : ℝ)..T_s, NormedSpace.exp (σ • A)) * B_D) *ᵥ d_k := by
    rw [← add_mulVec, ← Matrix.add_mul, hint_adj]
  calc
    NormedSpace.exp (T_s • A) *ᵥ e t_k +
        ((∫ σ in (t_k + T_s - t_1)..T_s, NormedSpace.exp (σ • A)) * B) *ᵥ δu_prev +
        ((∫ σ in (t_k + T_s - t_1)..T_s, NormedSpace.exp (σ • A)) * B_D) *ᵥ d_k +
        ((∫ σ in (0 : ℝ)..(t_k + T_s - t_1), NormedSpace.exp (σ • A)) * B) *ᵥ δu_k +
        ((∫ σ in (0 : ℝ)..(t_k + T_s - t_1), NormedSpace.exp (σ • A)) * B_D) *ᵥ d_k
      = NormedSpace.exp (T_s • A) *ᵥ e t_k +
          ((∫ σ in (0 : ℝ)..(t_k + T_s - t_1), NormedSpace.exp (σ • A)) * B) *ᵥ δu_k +
          ((∫ σ in (t_k + T_s - t_1)..T_s, NormedSpace.exp (σ • A)) * B) *ᵥ δu_prev +
          (((∫ σ in (0 : ℝ)..(t_k + T_s - t_1), NormedSpace.exp (σ • A)) * B_D) *ᵥ d_k +
            ((∫ σ in (t_k + T_s - t_1)..T_s, NormedSpace.exp (σ • A)) * B_D) *ᵥ d_k) := by
          abel
    _ = NormedSpace.exp (T_s • A) *ᵥ e t_k +
          ((∫ σ in (0 : ℝ)..(t_k + T_s - t_1), NormedSpace.exp (σ • A)) * B) *ᵥ δu_k +
          ((∫ σ in (t_k + T_s - t_1)..T_s, NormedSpace.exp (σ • A)) * B) *ᵥ δu_prev +
          ((∫ σ in (0 : ℝ)..T_s, NormedSpace.exp (σ • A)) * B_D) *ᵥ d_k := by
          rw [hd_comb]

/-- Augmented lifted state `\tilde{ξ}_k = [e_k^T, δu_{k-1}^T]^T`
(, line 327). -/
def liftedState {n m : Type*} (e_k : n → ℝ) (δu_prev : m → ℝ) : n ⊕ m → ℝ :=
  Sum.elim e_k δu_prev

@[simp]
lemma liftedState_inl {n m : Type*} (e_k : n → ℝ) (δu_prev : m → ℝ) (i : n) :
    liftedState e_k δu_prev (Sum.inl i) = e_k i := by
  simp [liftedState]

@[simp]
lemma liftedState_inr {n m : Type*} (e_k : n → ℝ) (δu_prev : m → ℝ) (j : m) :
    liftedState e_k δu_prev (Sum.inr j) = δu_prev j := by
  simp [liftedState]

/-- Time-varying lifted state matrix `\tilde{A}(η)` (, lines 334–337) for
`η = t_{k+1} - t^1`. -/
noncomputable def liftedStateMatrix {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (T_s η : ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks
    (NormedSpace.exp (T_s • A))
    ((∫ σ in η..T_s, NormedSpace.exp (σ • A)) * B)
    0
    0

/-- Time-varying lifted input matrix `\tilde{B}(η)` (, lines 337–340) for
`η = t_{k+1} - t^1`. -/
noncomputable def liftedInputMatrix {n m : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (η : ℝ) : Matrix (n ⊕ m) m ℝ :=
  Matrix.fromRows ((∫ σ in (0 : ℝ)..η, NormedSpace.exp (σ • A)) * B) 1

/-- Lifted disturbance matrix `\tilde{B}_d` (, lines 340–343). -/
noncomputable def liftedDisturbanceMatrix {n m p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B_D : Matrix n p ℝ) (T_s : ℝ) : Matrix (n ⊕ m) p ℝ :=
  Matrix.fromRows ((∫ σ in (0 : ℝ)..T_s, NormedSpace.exp (σ • A)) * B_D) 0

/-- Exact lifted state-space update equation (, lines 334–344):
`\tilde{ξ}_{k+1} = \tilde{A}(η) \tilde{ξ}_k + \tilde{B}(η) δu_k + \tilde{B}_d d_k`
where `η = t_{k+1} - t^1`. -/
theorem lifted_system_step {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (B_D : Matrix n p ℝ)
    (T_s η : ℝ) (e_k e_next : n → ℝ) (δu_prev δu_k : m → ℝ) (d_k : p → ℝ)
    (he : e_next =
      NormedSpace.exp (T_s • A) *ᵥ e_k +
        ((∫ σ in (0 : ℝ)..η, NormedSpace.exp (σ • A)) * B) *ᵥ δu_k +
        ((∫ σ in η..T_s, NormedSpace.exp (σ • A)) * B) *ᵥ δu_prev +
        ((∫ σ in (0 : ℝ)..T_s, NormedSpace.exp (σ • A)) * B_D) *ᵥ d_k) :
    liftedState e_next δu_k =
      liftedStateMatrix A B T_s η *ᵥ liftedState e_k δu_prev +
        liftedInputMatrix A B η *ᵥ δu_k +
        liftedDisturbanceMatrix A B_D T_s *ᵥ d_k := by
  ext idx
  rcases idx with i | j
  · simp [liftedState, liftedStateMatrix, liftedInputMatrix, liftedDisturbanceMatrix,
      Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec, he]
    ring
  · simp [liftedState, liftedStateMatrix, liftedInputMatrix, liftedDisturbanceMatrix,
      Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec]

/-- Input transition matrix `Γ(η) = (∫_0^η exp(σ • A) dσ) * B`. -/
noncomputable def inputGainIntegral {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (η : ℝ) : Matrix n m ℝ :=
  (∫ σ in (0 : ℝ)..η, NormedSpace.exp (σ • A)) * B

lemma inputGainIntegral_tail {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (T_s η : ℝ) :
    (∫ σ in η..T_s, NormedSpace.exp (σ • A)) * B =
      inputGainIntegral A B T_s - inputGainIntegral A B η := by
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_exp_smul A).intervalIntegrable (μ := MeasureTheory.volume) 0 η)
    ((continuous_exp_smul A).intervalIntegrable (μ := MeasureTheory.volume) η T_s)
  have hsub : (∫ σ in η..T_s, NormedSpace.exp (σ • A)) =
      (∫ σ in (0 : ℝ)..T_s, NormedSpace.exp (σ • A)) -
        (∫ σ in (0 : ℝ)..η, NormedSpace.exp (σ • A)) := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact hadj
  simp [inputGainIntegral, hsub, Matrix.sub_mul]

/-- Nominal center matrix `\bar{Γ} = (1 / 2) • (Γ(η_min) + Γ(η_max))` of the uncertain input
gain interval `[η_min, η_max]`. -/
noncomputable def nominalInputGain {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (η_min η_max : ℝ) : Matrix n m ℝ :=
  (1 / 2 : ℝ) • (inputGainIntegral A B η_min + inputGainIntegral A B η_max)

private lemma continuous_inputGainIntegral {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    Continuous (fun η : ℝ ↦ inputGainIntegral A B η) := by
  have hint : Continuous (fun η : ℝ ↦ ∫ σ in (0 : ℝ)..η, NormedSpace.exp (σ • A)) :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ (continuous_exp_smul A).intervalIntegrable (μ := MeasureTheory.volume) a b) 0
  exact (rightMulCLM B).continuous.comp hint

private lemma exists_uncertainty_bound {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (η_min η_max : ℝ) :
    ∃ C : ℝ, ∀ η ∈ Set.Icc η_min η_max,
      l2OpNorm (inputGainIntegral A B η - nominalInputGain A B η_min η_max) ≤ C := by
  have hcont : Continuous
      (fun η : ℝ ↦ inputGainIntegral A B η - nominalInputGain A B η_min η_max) :=
    (continuous_inputGainIntegral A B).sub continuous_const
  have hcontNorm : Continuous
      (fun η : ℝ ↦ l2OpNorm (inputGainIntegral A B η - nominalInputGain A B η_min η_max)) :=
    continuous_l2OpNorm.comp hcont
  have hcontOn : ContinuousOn
      (fun η : ℝ ↦ l2OpNorm (inputGainIntegral A B η - nominalInputGain A B η_min η_max))
      (Set.Icc η_min η_max) :=
    hcontNorm.continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontOn
  refine ⟨C, fun η hη ↦ ?_⟩
  have hle := hC η hη
  rw [Real.norm_eq_abs] at hle
  exact (le_abs_self _).trans hle

/-- Strictly positive scaling bound `M > 0` dominating the induced Euclidean `L^2` operator norm
`‖Γ(η) - \bar{Γ}‖ < M` uniformly for all `η ∈ [η_min, η_max]`. -/
noncomputable def uncertaintyRadius {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (η_min η_max : ℝ) : ℝ :=
  max 0 (Classical.choose (exists_uncertainty_bound A B η_min η_max)) + 1

lemma uncertaintyRadius_pos {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (η_min η_max : ℝ) :
    0 < uncertaintyRadius A B η_min η_max := by
  have h0 : 0 ≤ max 0 (Classical.choose (exists_uncertainty_bound A B η_min η_max)) :=
    le_max_left 0 _
  simp only [uncertaintyRadius]
  linarith

private lemma l2OpNorm_inputGain_sub_nominal_lt_radius {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {η_min η_max η : ℝ}
    (hη : η ∈ Set.Icc η_min η_max) :
    l2OpNorm (inputGainIntegral A B η - nominalInputGain A B η_min η_max) <
      uncertaintyRadius A B η_min η_max := by
  have hC := Classical.choose_spec (exists_uncertainty_bound A B η_min η_max) η hη
  have hmax : Classical.choose (exists_uncertainty_bound A B η_min η_max) ≤
      max 0 (Classical.choose (exists_uncertainty_bound A B η_min η_max)) :=
    le_max_right 0 _
  simp only [uncertaintyRadius]
  linarith

/-- Nominal LFT state matrix `\tilde{A}` (, line 349). -/
noncomputable def lftStateMatrix {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (T_s η_min η_max : ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks
    (NormedSpace.exp (T_s • A))
    (inputGainIntegral A B T_s - nominalInputGain A B η_min η_max)
    0
    0

/-- Nominal LFT control input matrix `\tilde{B}` (, line 349). -/
noncomputable def lftInputMatrix {n m : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (η_min η_max : ℝ) : Matrix (n ⊕ m) m ℝ :=
  Matrix.fromRows (nominalInputGain A B η_min η_max) 1

/-- Nominal LFT disturbance input matrix `\tilde{B}_D` (, line 349). -/
noncomputable def lftDisturbanceMatrix {n m p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B_D : Matrix n p ℝ) (T_s : ℝ) : Matrix (n ⊕ m) p ℝ :=
  liftedDisturbanceMatrix A B_D T_s

/-- LFT perturbation input matrix `\tilde{B}_p` (, line 349). -/
noncomputable def lftPerturbationInputMatrix {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (η_min η_max : ℝ) : Matrix (n ⊕ m) n ℝ :=
  Matrix.fromRows (uncertaintyRadius A B η_min η_max • (1 : Matrix n n ℝ)) 0

/-- LFT perturbation output state matrix `\tilde{C}_q` (, line 355). -/
def lftPerturbationOutputStateMatrix {n m : Type*} [DecidableEq m] : Matrix m (n ⊕ m) ℝ :=
  Matrix.fromCols 0 (-1)

/-- LFT perturbation output input matrix `\tilde{D}_q` (, line 355). -/
def lftPerturbationOutputInputMatrix {m : Type*} [DecidableEq m] : Matrix m m ℝ :=
  1

/-- Normalized time-varying LFT uncertainty block `\Delta_k` (, line 352) for
`η = t_{k+1} - t^1`. -/
noncomputable def lftDeltaBlock {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (η_min η_max η : ℝ) : Matrix n m ℝ :=
  (uncertaintyRadius A B η_min η_max)⁻¹ •
    (inputGainIntegral A B η - nominalInputGain A B η_min η_max)

/-- Strict induced Euclidean `L^2` operator norm bound `‖\Delta_k‖ < 1` (, line 357)
for every actuation window `η ∈ [η_min, η_max]`. -/
theorem lftDeltaBlock_norm_lt_one {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {η_min η_max η : ℝ}
    (hη : η ∈ Set.Icc η_min η_max) :
    open scoped Matrix.Norms.L2Operator in
    ‖lftDeltaBlock A B η_min η_max η‖ < 1 := by
  change l2OpNorm (lftDeltaBlock A B η_min η_max η) < 1
  have hM : 0 < uncertaintyRadius A B η_min η_max := uncertaintyRadius_pos A B η_min η_max
  have hlt := l2OpNorm_inputGain_sub_nominal_lt_radius A B hη
  rw [lftDeltaBlock, l2OpNorm_smul, abs_inv, abs_of_pos hM, inv_mul_lt_one₀ hM]
  exact hlt

/-- Exact equivalence between the time-varying lifted system and the
norm-bounded LFT uncertain representation. -/
theorem lft_embedding_exact {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (B_D : Matrix n p ℝ)
    (T_s η_min η_max η : ℝ) (ξ_k : n ⊕ m → ℝ) (δu_k : m → ℝ) (d_k : p → ℝ) :
    let q_k := lftPerturbationOutputStateMatrix *ᵥ ξ_k +
      lftPerturbationOutputInputMatrix *ᵥ δu_k
    let p_k := lftDeltaBlock A B η_min η_max η *ᵥ q_k
    lftStateMatrix A B T_s η_min η_max *ᵥ ξ_k +
        lftInputMatrix A B η_min η_max *ᵥ δu_k +
        lftDisturbanceMatrix A B_D T_s *ᵥ d_k +
        lftPerturbationInputMatrix A B η_min η_max *ᵥ p_k =
      liftedStateMatrix A B T_s η *ᵥ ξ_k +
        liftedInputMatrix A B η *ᵥ δu_k +
        liftedDisturbanceMatrix A B_D T_s *ᵥ d_k := by
  intro q_k p_k
  have hM : uncertaintyRadius A B η_min η_max ≠ 0 :=
    (uncertaintyRadius_pos A B η_min η_max).ne'
  have hp : ∀ i : n, ((uncertaintyRadius A B η_min η_max • (1 : Matrix n n ℝ)) *ᵥ p_k) i =
      ((inputGainIntegral A B η - nominalInputGain A B η_min η_max) *ᵥ q_k) i := by
    intro i
    have hp_vec : (uncertaintyRadius A B η_min η_max • (1 : Matrix n n ℝ)) *ᵥ p_k =
        (inputGainIntegral A B η - nominalInputGain A B η_min η_max) *ᵥ q_k := by
      simp only [p_k, lftDeltaBlock, smul_mulVec, one_mulVec, smul_smul,
        mul_inv_cancel₀ hM, one_smul]
    exact congr_fun hp_vec i
  ext idx
  rcases idx with i | j
  · have htop :
        (lftStateMatrix A B T_s η_min η_max *ᵥ ξ_k) (Sum.inl i) +
          (lftInputMatrix A B η_min η_max *ᵥ δu_k) (Sum.inl i) +
          (lftDisturbanceMatrix (m := m) A B_D T_s *ᵥ d_k) (Sum.inl i) +
          (lftPerturbationInputMatrix A B η_min η_max *ᵥ p_k) (Sum.inl i) =
        (liftedStateMatrix A B T_s η *ᵥ ξ_k) (Sum.inl i) +
          (liftedInputMatrix A B η *ᵥ δu_k) (Sum.inl i) +
          (liftedDisturbanceMatrix (m := m) A B_D T_s *ᵥ d_k) (Sum.inl i) := by
      have hp_i := hp i
      have hq_vec : q_k = δu_k - fun r ↦ ξ_k (Sum.inr r) := by
        ext r
        simp [q_k, lftPerturbationOutputStateMatrix, lftPerturbationOutputInputMatrix,
          Matrix.fromCols_mulVec, neg_mulVec]
        ring
      rw [hq_vec] at hp_i
      simp only [lftStateMatrix, lftInputMatrix, lftDisturbanceMatrix,
        lftPerturbationInputMatrix, liftedStateMatrix, liftedInputMatrix,
        liftedDisturbanceMatrix, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec,
        Sum.elim_inl, inputGainIntegral_tail]
      rw [hp_i]
      simp only [inputGainIntegral, sub_mulVec, mulVec_sub, Pi.add_apply, Pi.sub_apply,
        integral_same, Matrix.zero_mul, zero_mulVec, Pi.zero_apply, Function.comp_def]
      ring
    simpa only [Pi.add_apply] using htop
  · simp [lftStateMatrix, lftInputMatrix, lftDisturbanceMatrix,
      lftPerturbationInputMatrix, liftedStateMatrix, liftedInputMatrix,
      liftedDisturbanceMatrix, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec]

/-- End-to-end theorem for the remotely controlled skid-slip tracked mobile robot (–
): under synchronous sampling `T_s` and single-update delay window `[τ_min, τ_max]`
with `0 ≤ τ_min ≤ τ_max ≤ T_s`, the lifted tracking error
`\tilde{\xi}_k = [e_k^T, δu_{k-1}^T]^T ∈ ℝ^{3 ⊕ 2}` admits an exact norm-bounded LFT
representation with `‖Δ_k‖ < 1` in the induced Euclidean `L^2` operator norm. -/
theorem robot_ncs_lft_embedding (V_D D T_s τ_min τ_max : ℝ)
    (hτ_min : 0 ≤ τ_min) (hτ_max : τ_max ≤ T_s)
    {e : ℝ → Fin 3 → ℝ} (δu_prev δu_k : Fin 2 → ℝ) (d_k : Fin 2 → ℝ)
    {t_k t_1 : ℝ} (hwin : ActuationWindow τ_min τ_max t_k t_1)
    (he_pre_cont : ContinuousOn e (Set.Icc t_k t_1))
    (he_pre_deriv : ∀ t ∈ Set.Ioo t_k t_1,
      HasDerivAt e (linearStateMatrix V_D *ᵥ e t +
        linearInputMatrix *ᵥ δu_prev + linearSlipMatrix V_D D *ᵥ d_k) t)
    (he_post_cont : ContinuousOn e (Set.Icc t_1 (t_k + T_s)))
    (he_post_deriv : ∀ t ∈ Set.Ioo t_1 (t_k + T_s),
      HasDerivAt e (linearStateMatrix V_D *ᵥ e t +
        linearInputMatrix *ᵥ δu_k + linearSlipMatrix V_D D *ᵥ d_k) t) :
    let A := linearStateMatrix V_D
    let B := linearInputMatrix
    let B_D := linearSlipMatrix V_D D
    let η_min := T_s - τ_max
    let η_max := T_s - τ_min
    let η := (t_k + T_s) - t_1
    let ξ_k := liftedState (e t_k) δu_prev
    let ξ_next := liftedState (e (t_k + T_s)) δu_k
    let q_k := lftPerturbationOutputStateMatrix *ᵥ ξ_k +
      lftPerturbationOutputInputMatrix *ᵥ δu_k
    let p_k := lftDeltaBlock A B η_min η_max η *ᵥ q_k
    (open scoped Matrix.Norms.L2Operator in ‖lftDeltaBlock A B η_min η_max η‖ < 1) ∧
      ξ_next =
        lftStateMatrix A B T_s η_min η_max *ᵥ ξ_k +
          lftInputMatrix A B η_min η_max *ᵥ δu_k +
          lftDisturbanceMatrix A B_D T_s *ᵥ d_k +
          lftPerturbationInputMatrix A B η_min η_max *ᵥ p_k := by
  intro A B B_D η_min η_max η ξ_k ξ_next q_k p_k
  refine ⟨lftDeltaBlock_norm_lt_one A B hwin.eta_mem, ?_⟩
  have ht_lo : t_k ≤ t_1 := by
    linarith [hwin.sub_left_nonneg hτ_min]
  have ht_hi : t_1 ≤ t_k + T_s := by
    linarith [hwin.sub_right_nonneg hτ_max]
  have hdisc := discretization_recombined A B B_D δu_prev δu_k d_k
    ht_lo ht_hi he_pre_cont he_pre_deriv he_post_cont he_post_deriv
  have hstep := lifted_system_step A B B_D T_s η (e t_k) (e (t_k + T_s))
    δu_prev δu_k d_k hdisc
  have hexact := lft_embedding_exact A B B_D T_s η_min η_max η ξ_k δu_k d_k
  exact hstep.trans hexact.symm

/-- Non-vacuity sanity check: for non-degenerate robot parameters `R = 1 / 10`, `D = 1 / 2`,
`V_D = 1`, `T_s = 1 / 10`, `τ_min = 1 / 100`, `τ_max = 1 / 20`, actuation instant `t_1 = 3 / 100`,
and a non-zero state trajectory `e(t) = exp(t A) [1, 2, 3]ᵀ`, all hypotheses of
`robot_ncs_lft_embedding` hold jointly and yield a strict LFT norm bound `‖Δ_k‖ < 1`. -/
theorem robot_ncs_lft_embedding_nonvacuous :
    let V_D : ℝ := 1
    let D : ℝ := 1 / 2
    let T_s : ℝ := 1 / 10
    let τ_min : ℝ := 1 / 100
    let τ_max : ℝ := 1 / 20
    let t_k : ℝ := 0
    let t_1 : ℝ := 3 / 100
    let e : ℝ → Fin 3 → ℝ := fun t ↦ NormedSpace.exp (t • linearStateMatrix V_D) *ᵥ ![1, 2, 3]
    let A := linearStateMatrix V_D
    let B := linearInputMatrix
    let B_D := linearSlipMatrix V_D D
    let η_min := T_s - τ_max
    let η_max := T_s - τ_min
    let η := (t_k + T_s) - t_1
    let ξ_k := liftedState (e t_k) 0
    let ξ_next := liftedState (e (t_k + T_s)) 0
    let q_k := lftPerturbationOutputStateMatrix *ᵥ ξ_k + lftPerturbationOutputInputMatrix *ᵥ 0
    let p_k := lftDeltaBlock A B η_min η_max η *ᵥ q_k
    e 0 = ![1, 2, 3] ∧
      (open scoped Matrix.Norms.L2Operator in ‖lftDeltaBlock A B η_min η_max η‖ < 1) ∧
      ξ_next =
        lftStateMatrix A B T_s η_min η_max *ᵥ ξ_k +
          lftInputMatrix A B η_min η_max *ᵥ 0 +
          lftDisturbanceMatrix A B_D T_s *ᵥ 0 +
          lftPerturbationInputMatrix A B η_min η_max *ᵥ p_k := by
  intro V_D D T_s τ_min τ_max t_k t_1 e A B B_D η_min η_max η ξ_k ξ_next q_k p_k
  have hτ_min : 0 ≤ τ_min := by norm_num [τ_min]
  have hτ_max : τ_max ≤ T_s := by norm_num [τ_max, T_s]
  have hwin : ActuationWindow τ_min τ_max t_k t_1 := by
    constructor <;> norm_num [t_1, t_k, τ_min, τ_max]
  have he_cont : Continuous e :=
    (rightMulVecCLM ![1, 2, 3]).continuous.comp (continuous_exp_smul A)
  have he_deriv : ∀ t : ℝ,
      HasDerivAt e (A *ᵥ e t + B *ᵥ (0 : Fin 2 → ℝ) + B_D *ᵥ (0 : Fin 2 → ℝ)) t := by
    intro t
    have he_eq : e = fun s : ℝ ↦ ![1, 2 + 3 * s, 3] := by
      ext s i
      fin_cases i <;>
        simp [e, V_D, exp_smul_linearStateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          mul_comm]
    have hrhs : A *ᵥ e t + B *ᵥ (0 : Fin 2 → ℝ) + B_D *ᵥ (0 : Fin 2 → ℝ) = ![0, 3, 0] := by
      rw [he_eq]
      ext i
      fin_cases i <;>
        simp [A, V_D, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hrhs, he_eq]
    refine hasDerivAt_pi.2 fun i ↦ ?_
    fin_cases i
    · simpa using hasDerivAt_const t (1 : ℝ)
    · simpa using ((hasDerivAt_id t).const_mul (3 : ℝ)).const_add (2 : ℝ)
    · simpa using hasDerivAt_const t (3 : ℝ)
  refine ⟨?_, robot_ncs_lft_embedding V_D D T_s τ_min τ_max hτ_min hτ_max 0 0 0 hwin
    he_cont.continuousOn (fun t _ ↦ he_deriv t)
    he_cont.continuousOn (fun t _ ↦ he_deriv t)⟩
  simp [e, NormedSpace.exp_zero]

end Papers.arxiv_2303_03033
