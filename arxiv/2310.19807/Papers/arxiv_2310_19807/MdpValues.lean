module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangchen Lan, Han Wang, James Anderson,
   Christopher Brinton, Vaneet Aggarwal, "Improved Communication Efficiency in Federated Natural
   Policy Gradient via ADMM-based Gradient Updates", arXiv:2310.19807 (v1),
   https://arxiv.org/abs/2310.19807. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Euclidean Matrix Action and Discounted Markov Decision Process Values

Euclidean matrix-vector operators, discrete-time discounted Markov decision process (MDP) state and
action value functions on arbitrary measurable state spaces with finite measurable action spaces,
Bellman expectation identities, discounted state-action visitation measures, optimal return, and
the Kakade-Langford performance difference lemma.

## Main declarations

- **Matrix-vector action on `EuclideanSpace ℝ (Fin d)`**: `matVec`, `inner_matVec_right`,
  `inner_matVec_left`, `inner_matVec_comm`, `matVec_inv_mulVec`, `matVec_mulVec_inv`,
  `norm_matVec_le_of_posSemidef_quadratic_upper_bound`.
- **Continuous-state Markov transition primitives**: `stepStateMeasure`, `policyActionMeasure`,
  `stateDist`, `stateActionDist`, `stateDist_succ_eq_first_step`,
  `stateActionDist_succ_eq_first_step`, `integral_stepStateMeasure`,
  `integral_policyActionMeasure`, `integral_stateActionDist`.
- **Discounted MDP value functions and Bellman equations**: `stepExpectedReward`, `stateValue`,
  `actionValue`, `advantage`, `visitationMeasure`, `expectedReturn`, `optimalReturn`,
  `stateValue_eq_sum_actionValue`, `sum_policy_advantage_eq_zero`,
  `expectedReturn_sub_eq_visitation_advantage`.
- **Value, visitation, and suboptimality bounds**: `stateValue_nonneg`, `stateValue_le`,
  `actionValue_nonneg`, `actionValue_le`, `abs_advantage_le`, `expectedReturn_nonneg`,
  `expectedReturn_le`, `expectedReturn_sub_le`, `expectedReturn_le_optimalReturn`,
  `optimalReturn_le`, `optimalReturn_sub_expectedReturn_le`,
  `isProbabilityMeasure_visitationMeasure`, `integral_visitationMeasure`,
  `visitationMeasure_univ_toReal`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2310.19807v1`, Section 2):

- `\label{v_value}`, `\label{q_value}`: `stepStateMeasure`, `policyActionMeasure`, `stateDist`,
  `stateActionDist`, `stepExpectedReward`, `stateValue`, `actionValue`, `advantage`,
  `stateValue_eq_sum_actionValue`, `sum_policy_advantage_eq_zero`, `stateValue_nonneg`,
  `stateValue_le`, `actionValue_nonneg`, `actionValue_le`, `abs_advantage_le`.
- `\label{visitation}`, `\label{j_value}`: `visitationMeasure`, `expectedReturn`,
  `optimalReturn`, `expectedReturn_sub_eq_visitation_advantage`, `expectedReturn_nonneg`,
  `expectedReturn_le`, `expectedReturn_sub_le`, `expectedReturn_le_optimalReturn`,
  `optimalReturn_sub_expectedReturn_le`, `isProbabilityMeasure_visitationMeasure`,
  `integral_visitationMeasure`, `visitationMeasure_univ_toReal`.

## Formalization Notes

None in Section 2; see `Papers/arxiv_2310_19807/README.md` (`## Formalization Notes`) for Section 4
and Appendix A items.
-/

public section

open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2310_19807

/-! ### Euclidean matrix-vector multiplication -/

section MatrixAction

variable {d : ℕ}

/-- Matrix-vector product of a real `d × d` matrix `M` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def matVec (M : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Matrix.mulVec M (WithLp.ofLp x))

/-- Definitional unfolding of `matVec`. -/
theorem matVec_def (M : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    matVec M x = WithLp.toLp 2 (Matrix.mulVec M (WithLp.ofLp x)) := by rfl

@[simp, grind =]
theorem ofLp_matVec (M : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    WithLp.ofLp (matVec M x) = Matrix.mulVec M (WithLp.ofLp x) := by rfl

@[simp, grind =]
theorem matVec_zero (M : Matrix (Fin d) (Fin d) ℝ) : matVec M 0 = 0 := by
  ext i; simp [matVec_def]

@[simp, grind =]
theorem zero_matVec (x : EuclideanSpace ℝ (Fin d)) : matVec 0 x = 0 := by
  ext i; simp [matVec_def]

@[simp, grind =]
theorem one_matVec (x : EuclideanSpace ℝ (Fin d)) : matVec 1 x = x := by
  ext i; simp [matVec_def]

theorem matVec_add (M : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    matVec M (x + y) = matVec M x + matVec M y := by
  ext i; simp [matVec_def, Matrix.mulVec_add]

theorem matVec_sub (M : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    matVec M (x - y) = matVec M x - matVec M y := by
  ext i; simp [matVec_def, Matrix.mulVec_sub]

theorem matVec_neg (M : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    matVec M (-x) = -matVec M x := by
  ext i; simp [matVec_def, Matrix.mulVec_neg]

theorem matVec_smul (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    matVec M (c • x) = c • matVec M x := by
  ext i; simp [matVec_def, Matrix.mulVec_smul]

theorem add_matVec (M N : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    matVec (M + N) x = matVec M x + matVec N x := by
  ext i; simp [matVec_def, Matrix.add_mulVec]

theorem sub_matVec (M N : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    matVec (M - N) x = matVec M x - matVec N x := by
  ext i; simp [matVec_def, Matrix.sub_mulVec]

theorem smul_matVec (c : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    matVec (c • M) x = c • matVec M x := by
  ext i; simp [matVec_def, Matrix.smul_mulVec]

theorem sum_matVec {ι : Type*} (s : Finset ι) (M : ι → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    matVec (∑ i ∈ s, M i) x = ∑ i ∈ s, matVec (M i) x := by
  ext j; simp [matVec_def, Matrix.sum_mulVec, Finset.sum_apply]

theorem matVec_mul (M N : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    matVec (M * N) x = matVec M (matVec N x) := by
  ext i; simp [matVec_def, Matrix.mulVec_mulVec]

/-- Real Euclidean inner product `⟪x, matVec M y⟫` expressed as a dot product. -/
theorem inner_matVec_right (M : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, matVec M y⟫ = dotProduct (WithLp.ofLp x) (Matrix.mulVec M (WithLp.ofLp y)) := by
  rw [PiLp.inner_apply]
  simp [dotProduct, mul_comm]

/-- Real Euclidean inner product `⟪matVec M x, y⟫` expressed as a dot product. -/
theorem inner_matVec_left (M : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪matVec M x, y⟫ = dotProduct (Matrix.mulVec M (WithLp.ofLp x)) (WithLp.ofLp y) := by
  rw [real_inner_comm, inner_matVec_right, dotProduct_comm]

/-- Symmetry of `matVec M` under the Euclidean inner product when `M` is Hermitian. -/
theorem inner_matVec_comm {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪matVec M x, y⟫ = ⟪x, matVec M y⟫ := by
  rw [inner_matVec_left, inner_matVec_right]
  have hcomm := hM.star_dotProduct_mulVec_comm (WithLp.ofLp x) (WithLp.ofLp y)
  simpa [dotProduct_comm] using hcomm.symm

/-- Left-inverse cancellation `matVec M⁻¹ (matVec M x) = x` for positive definite `M`. -/
theorem matVec_inv_mulVec {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    matVec M⁻¹ (matVec M x) = x := by
  have := hM.isUnit.invertible
  ext i
  simp [matVec_def, Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible]

/-- Right-inverse cancellation `matVec M (matVec M⁻¹ x) = x` for positive definite `M`. -/
theorem matVec_mulVec_inv {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    matVec M (matVec M⁻¹ x) = x := by
  have := hM.isUnit.invertible
  ext i
  simp [matVec_def, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible]

/-- Strict positivity `0 < ⟪x, matVec M x⟫` for nonzero `x` when `M` is positive definite. -/
theorem inner_matVec_pos {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    0 < ⟪x, matVec M x⟫ := by
  rw [inner_matVec_right]
  have hx' : WithLp.ofLp x ≠ 0 := fun h0 ↦ hx (by ext i; exact congrFun h0 i)
  simpa using hM.dotProduct_mulVec_pos hx'

/-- Nonnegativity `0 ≤ ⟪x, matVec M x⟫` when `M` is positive semidefinite. -/
theorem inner_matVec_nonneg {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪x, matVec M x⟫ := by
  rw [inner_matVec_right]
  simpa using hM.dotProduct_mulVec_nonneg (WithLp.ofLp x)

/-- Operator-norm bound `‖matVec M v‖ ≤ B * ‖v‖` for any positive semidefinite matrix `M` whose
Rayleigh quotient is bounded above by `B * ‖x‖^2`. -/
theorem norm_matVec_le_of_posSemidef_quadratic_upper_bound {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {B : ℝ} (hB : 0 ≤ B)
    (hup : ∀ x : EuclideanSpace ℝ (Fin d), ⟪x, matVec M x⟫ ≤ B * ‖x‖ ^ 2)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖matVec M v‖ ≤ B * ‖v‖ := by
  by_cases hMv : matVec M v = 0
  · simp [hMv, mul_nonneg hB (norm_nonneg v)]
  · have hv : v ≠ 0 := fun h0 ↦ hMv (by simp [h0])
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hMv_pos : 0 < ‖matVec M v‖ := norm_pos_iff.mpr hMv
    let vHat : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
    let uHat : EuclideanSpace ℝ (Fin d) := ‖matVec M v‖⁻¹ • matVec M v
    have hvHat : ‖vHat‖ = 1 := by
      simp [vHat, norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have huHat : ‖uHat‖ = 1 := by
      simp [uHat, norm_smul, inv_mul_cancel₀ hMv_pos.ne']
    have hpsd : 0 ≤ ⟪vHat - uHat, matVec M (vHat - uHat)⟫ :=
      inner_matVec_nonneg hM (vHat - uHat)
    have hexp : ⟪vHat - uHat, matVec M (vHat - uHat)⟫ =
        ⟪vHat, matVec M vHat⟫ - 2 * ⟪uHat, matVec M vHat⟫ + ⟪uHat, matVec M uHat⟫ := by
      rw [matVec_sub, inner_sub_left, inner_sub_right, inner_sub_right,
        ← inner_matVec_comm hM.isHermitian vHat uHat, real_inner_comm (matVec M vHat) uHat]
      ring
    have h1 : ⟪vHat, matVec M vHat⟫ ≤ B := by simpa [hvHat] using hup vHat
    have h2 : ⟪uHat, matVec M uHat⟫ ≤ B := by simpa [huHat] using hup uHat
    have hpair : ⟪uHat, matVec M vHat⟫ ≤ B := by linarith
    have heval : ⟪uHat, matVec M vHat⟫ = ‖matVec M v‖ / ‖v‖ := by
      dsimp only [uHat, vHat]
      rw [matVec_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
      field_simp [hv_pos.ne', hMv_pos.ne']
    rw [heval, div_le_iff₀ hv_pos] at hpair
    exact hpair

end MatrixAction

/-! ### Discrete-time discounted MDP value functions, Bellman equations, and visitation -/

open MeasureTheory

section MdpMarkovDists

/-- Total real probability mass of any finite-support `PMF` equals `1`. -/
theorem sum_pmf_toReal {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ x : α, (μ x).toReal = 1 := by
  have hsum : ∑' x : α, μ x = 1 := μ.tsum_coe
  rw [tsum_fintype] at hsum
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_sum (fun x _ ↦ μ.apply_ne_top x), ENNReal.toReal_one] at hreal
  exact hreal

/-- Joint measurability of `fun p : S × A ↦ f p.1 p.2` from measurability of `f · a` for
every `a : A` on a countable action space with measurable singletons. -/
theorem measurable_uncurry_of_forall {S A α : Type*}
    [MeasurableSpace S] [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    [MeasurableSpace α] {f : S → A → α} (hf : ∀ a, Measurable (fun s ↦ f s a)) :
    Measurable (fun p : S × A ↦ f p.1 p.2) := by
  intro t ht
  have heq : (fun p : S × A ↦ f p.1 p.2) ⁻¹' t =
      ⋃ a : A, ((fun s ↦ f s a) ⁻¹' t) ×ˢ {a} := by
    ext ⟨s, a⟩
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun a ↦ (hf a ht).prod (measurableSet_singleton a)

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

omit [MeasurableSpace A] in
private theorem measurable_pmf_apply {π : S → PMF A}
    (hπ : ∀ a, Measurable (fun s ↦ (π s a).toReal)) (a : A) :
    Measurable (fun s ↦ π s a) := by
  have heq : (fun s ↦ π s a) = fun s ↦ ENNReal.ofReal ((π s a).toReal) := by
    funext s
    exact (ENNReal.ofReal_toReal ((π s).apply_ne_top a)).symm
  rw [heq]
  exact ENNReal.measurable_ofReal.comp (hπ a)

/-- One-step state transition measure starting from state `s` under transition kernel `P` and
stochastic policy `π`. -/
noncomputable def stepStateMeasure (P : ProbabilityTheory.Kernel (S × A) S)
    (π : S → PMF A) (s : S) : Measure S :=
  Measure.sum (fun a : A ↦ (π s a) • P (s, a))

theorem stepStateMeasure_def (P : ProbabilityTheory.Kernel (S × A) S)
    (π : S → PMF A) (s : S) :
    stepStateMeasure P π s = Measure.sum (fun a : A ↦ (π s a) • P (s, a)) := by rfl

/-- Measurability of `stepStateMeasure P π` into `Measure S`. -/
theorem measurable_stepStateMeasure [Finite A]
    (P : ProbabilityTheory.Kernel (S × A) S) (π : S → PMF A)
    (hπ : ∀ a, Measurable (fun s ↦ (π s a).toReal)) :
    Measurable (stepStateMeasure P π) := by
  have : Fintype A := Fintype.ofFinite A
  refine Measure.measurable_of_measurable_coe _ fun u hu ↦ ?_
  simp_rw [stepStateMeasure_def, Measure.sum_apply _ hu, tsum_fintype, smul_apply, smul_eq_mul]
  refine Finset.measurable_fun_sum _ fun a _ ↦ ?_
  exact (measurable_pmf_apply hπ a).mul
    ((P.measurable_coe hu).comp (measurable_id.prodMk measurable_const))

/-- Each `stepStateMeasure P π s` is a probability measure when `P` is a Markov kernel. -/
instance isProbabilityMeasure_stepStateMeasure
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    (π : S → PMF A) (s : S) :
    IsProbabilityMeasure (stepStateMeasure P π s) := by
  constructor
  rw [stepStateMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact (π s).tsum_coe

/-- One-step state-action policy measure concentrated on `{s} × A`. -/
noncomputable def policyActionMeasure (π : S → PMF A) (s : S) : Measure (S × A) :=
  Measure.sum (fun a : A ↦ (π s a) • Measure.dirac (s, a))

theorem policyActionMeasure_def (π : S → PMF A) (s : S) :
    policyActionMeasure π s = Measure.sum (fun a : A ↦ (π s a) • Measure.dirac (s, a)) := by rfl

/-- Measurability of `policyActionMeasure π` into `Measure (S × A)`. -/
theorem measurable_policyActionMeasure [Finite A] (π : S → PMF A)
    (hπ : ∀ a, Measurable (fun s ↦ (π s a).toReal)) :
    Measurable (policyActionMeasure π) := by
  have : Fintype A := Fintype.ofFinite A
  refine Measure.measurable_of_measurable_coe _ fun u hu ↦ ?_
  simp_rw [policyActionMeasure_def, Measure.sum_apply _ hu, tsum_fintype,
    smul_apply, smul_eq_mul, Measure.dirac_apply' _ hu]
  refine Finset.measurable_fun_sum _ fun a _ ↦ ?_
  exact (measurable_pmf_apply hπ a).mul
    ((measurable_one.indicator hu).comp (measurable_id.prodMk measurable_const))

/-- Each `policyActionMeasure π s` is a probability measure. -/
instance isProbabilityMeasure_policyActionMeasure (π : S → PMF A) (s : S) :
    IsProbabilityMeasure (policyActionMeasure π s) := by
  constructor
  rw [policyActionMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact (π s).tsum_coe

/-- State distribution at step `t` starting from `s₀` under transition kernel `P` and
stochastic policy `π`. -/
noncomputable def stateDist (P : ProbabilityTheory.Kernel (S × A) S)
    (π : S → PMF A) : ℕ → S → Measure S
  | 0, s₀ => Measure.dirac s₀
  | t + 1, s₀ => (stateDist P π t s₀).bind (stepStateMeasure P π)

@[simp]
theorem stateDist_zero (P : ProbabilityTheory.Kernel (S × A) S) (π : S → PMF A) (s₀ : S) :
    stateDist P π 0 s₀ = Measure.dirac s₀ := by rfl

@[simp]
theorem stateDist_succ (P : ProbabilityTheory.Kernel (S × A) S) (π : S → PMF A)
    (t : ℕ) (s₀ : S) :
    stateDist P π (t + 1) s₀ = (stateDist P π t s₀).bind (stepStateMeasure P π) := by rfl

/-- Measurability of `stateDist P π t` into `Measure S`. -/
theorem measurable_stateDist [Finite A]
    (P : ProbabilityTheory.Kernel (S × A) S) (π : S → PMF A)
    (hπ : ∀ a, Measurable (fun s ↦ (π s a).toReal)) :
    ∀ t : ℕ, Measurable (stateDist P π t)
  | 0 => Measure.measurable_dirac
  | t + 1 =>
    (Measure.measurable_bind' (measurable_stepStateMeasure P π hπ)).comp
      (measurable_stateDist P π hπ t)

/-- Each `stateDist P π t s₀` is a probability measure when `P` is a Markov kernel and
`π` is measurable. -/
theorem isProbabilityMeasure_stateDist [Finite A]
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    (π : S → PMF A) (hπ : ∀ a, Measurable (fun s ↦ (π s a).toReal)) :
    ∀ t : ℕ, ∀ s₀ : S, IsProbabilityMeasure (stateDist P π t s₀)
  | 0, s₀ => by
    rw [stateDist_zero]
    infer_instance
  | t + 1, s₀ => by
    have : IsProbabilityMeasure (stateDist P π t s₀) :=
      isProbabilityMeasure_stateDist P π hπ t s₀
    constructor
    rw [stateDist_succ, Measure.bind_apply MeasurableSet.univ
      (measurable_stepStateMeasure P π hπ).aemeasurable]
    simp

/-- Joint state-action distribution at step `t` starting from `s₀`. -/
noncomputable def stateActionDist (P : ProbabilityTheory.Kernel (S × A) S)
    (π : S → PMF A) (t : ℕ) (s₀ : S) : Measure (S × A) :=
  (stateDist P π t s₀).bind (policyActionMeasure π)

theorem stateActionDist_def (P : ProbabilityTheory.Kernel (S × A) S)
    (π : S → PMF A) (t : ℕ) (s₀ : S) :
    stateActionDist P π t s₀ = (stateDist P π t s₀).bind (policyActionMeasure π) := by rfl

/-- Measurability of `stateActionDist P π t` into `Measure (S × A)`. -/
theorem measurable_stateActionDist [Finite A]
    (P : ProbabilityTheory.Kernel (S × A) S) (π : S → PMF A)
    (hπ : ∀ a, Measurable (fun s ↦ (π s a).toReal)) (t : ℕ) :
    Measurable (stateActionDist P π t) :=
  (Measure.measurable_bind' (measurable_policyActionMeasure π hπ)).comp
    (measurable_stateDist P π hπ t)

/-- Each `stateActionDist P π t s₀` is a probability measure when `P` is a Markov kernel and
`π` is measurable. -/
theorem isProbabilityMeasure_stateActionDist [Finite A]
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    (π : S → PMF A) (hπ : ∀ a, Measurable (fun s ↦ (π s a).toReal))
    (t : ℕ) (s₀ : S) :
    IsProbabilityMeasure (stateActionDist P π t s₀) := by
  have : IsProbabilityMeasure (stateDist P π t s₀) :=
    isProbabilityMeasure_stateDist P π hπ t s₀
  constructor
  rw [stateActionDist_def, Measure.bind_apply MeasurableSet.univ
    (measurable_policyActionMeasure π hπ).aemeasurable]
  simp

/-- Binding `policyActionMeasure π s` against transition kernel `P` yields
`stepStateMeasure P π s`. -/
theorem stepStateMeasure_eq_bind_kernel
    (P : ProbabilityTheory.Kernel (S × A) S) (π : S → PMF A) (s : S) :
    stepStateMeasure P π s = (policyActionMeasure π s).bind P := by
  ext u hu
  rw [stepStateMeasure_def, Measure.sum_apply _ hu,
    Measure.bind_apply hu P.aemeasurable, policyActionMeasure_def,
    lintegral_sum_measure]
  refine tsum_congr fun a ↦ ?_
  simp only [smul_apply, smul_eq_mul, lintegral_smul_measure,
    lintegral_dirac' _ (P.measurable_coe hu)]

/-- Pushing `stateActionDist P π t s₀` forward through transition kernel `P` gives
`stateDist P π (t + 1) s₀`. -/
theorem stateDist_succ_eq_bind_kernel [Finite A]
    (P : ProbabilityTheory.Kernel (S × A) S) (π : S → PMF A)
    (hπ : ∀ a, Measurable (fun s ↦ (π s a).toReal)) (t : ℕ) (s₀ : S) :
    stateDist P π (t + 1) s₀ = (stateActionDist P π t s₀).bind P := by
  rw [stateActionDist_def, Measure.bind_bind
    (measurable_policyActionMeasure π hπ).aemeasurable P.aemeasurable, stateDist_succ]
  exact Measure.bind_congr_right
    (Filter.Eventually.of_forall fun s ↦ stepStateMeasure_eq_bind_kernel P π s)

/-- First-step (Chapman-Kolmogorov) decomposition of `stateDist P π (t + 1) s₀`. -/
theorem stateDist_succ_eq_first_step [Finite A]
    (P : ProbabilityTheory.Kernel (S × A) S) (π : S → PMF A)
    (hπ : ∀ a, Measurable (fun s ↦ (π s a).toReal)) (t : ℕ) (s₀ : S) :
    stateDist P π (t + 1) s₀ = (stepStateMeasure P π s₀).bind (stateDist P π t) := by
  induction t generalizing s₀ with
  | zero =>
    rw [stateDist_succ, stateDist_zero,
      Measure.dirac_bind (measurable_stepStateMeasure P π hπ)]
    exact (Measure.bind_dirac (m := stepStateMeasure P π s₀)).symm
  | succ t ih =>
    rw [stateDist_succ, ih s₀,
      Measure.bind_bind (measurable_stateDist P π hπ t).aemeasurable
        (measurable_stepStateMeasure P π hπ).aemeasurable]
    exact Measure.bind_congr_right
      (Filter.Eventually.of_forall fun s₁ ↦ (stateDist_succ P π t s₁).symm)

/-- First-step decomposition of `stateActionDist P π (t + 1) s₀`. -/
theorem stateActionDist_succ_eq_first_step [Finite A]
    (P : ProbabilityTheory.Kernel (S × A) S) (π : S → PMF A)
    (hπ : ∀ a, Measurable (fun s ↦ (π s a).toReal)) (t : ℕ) (s₀ : S) :
    stateActionDist P π (t + 1) s₀ =
      (stepStateMeasure P π s₀).bind (stateActionDist P π t) := by
  rw [stateActionDist_def, stateDist_succ_eq_first_step P π hπ t s₀,
    Measure.bind_bind (measurable_stateDist P π hπ t).aemeasurable
      (measurable_policyActionMeasure π hπ).aemeasurable]
  exact Measure.bind_congr_right
    (Filter.Eventually.of_forall fun s₁ ↦ (stateActionDist_def P π t s₁).symm)

/-- Bochner integration against `stepStateMeasure P π s` expands as the policy-weighted
sum of transition integrals over actions `a : A`. -/
theorem integral_stepStateMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype A] (P : ProbabilityTheory.Kernel (S × A) S) (π : S → PMF A) (s : S)
    {f : S → E} (hf : Integrable f (stepStateMeasure P π s)) :
    ∫ s₁, f s₁ ∂(stepStateMeasure P π s) =
      ∑ a : A, (π s a).toReal • ∫ s₁, f s₁ ∂(P (s, a)) := by
  rw [stepStateMeasure_def, integral_sum_measure hf, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_smul_measure]

/-- Bochner integration against `policyActionMeasure π s` equals the policy-weighted sum
of `f (s, a)` for any strongly measurable `f : S × A → E`. -/
theorem integral_policyActionMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Fintype A] (π : S → PMF A) (s : S) {f : S × A → E}
    (hf : StronglyMeasurable f) :
    ∫ p, f p ∂(policyActionMeasure π s) = ∑ a : A, (π s a).toReal • f (s, a) := by
  have h_int : Integrable f (policyActionMeasure π s) := by
    refine integrable_sum_measure (fun a ↦ ?_) (hasSum_fintype _).summable
    exact (integrable_dirac' hf (by simp)).smul_measure ((π s).apply_ne_top a)
  rw [policyActionMeasure_def, integral_sum_measure h_int, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_smul_measure, integral_dirac' f (s, a) hf]

/-- Bochner integration against `stateActionDist P π t s₀` disintegrates into an integral
over `stateDist P π t s₀` of policy-weighted action averages. -/
theorem integral_stateActionDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Fintype A]
    (P : ProbabilityTheory.Kernel (S × A) S) (π : S → PMF A)
    (hπ : ∀ a, Measurable (fun s ↦ (π s a).toReal)) (t : ℕ) (s₀ : S)
    {f : S × A → E} (hf_meas : StronglyMeasurable f)
    (hf_int : Integrable f (stateActionDist P π t s₀)) :
    ∫ p, f p ∂(stateActionDist P π t s₀) =
      ∫ s, (∑ a : A, (π s a).toReal • f (s, a)) ∂(stateDist P π t s₀) := by
  rw [stateActionDist_def] at hf_int ⊢
  rw [Measure.integral_bind (measurable_policyActionMeasure π hπ).aemeasurable hf_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  exact integral_policyActionMeasure π s hf_meas

end MdpMarkovDists

section MdpValueDefs

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Expected one-step reward at step `t` starting from state `s₀`. -/
noncomputable def stepExpectedReward (P : ProbabilityTheory.Kernel (S × A) S)
    (r : S → A → ℝ) (π : S → PMF A) (t : ℕ) (s₀ : S) : ℝ :=
  ∫ p : S × A, r p.1 p.2 ∂(stateActionDist P π t s₀)

theorem stepExpectedReward_def (P : ProbabilityTheory.Kernel (S × A) S)
    (r : S → A → ℝ) (π : S → PMF A) (t : ℕ) (s₀ : S) :
    stepExpectedReward P r π t s₀ =
      ∫ p : S × A, r p.1 p.2 ∂(stateActionDist P π t s₀) := by rfl

/-- Infinite-horizon discounted state value function `V_π(s₀) = ∑' t, γ^t * E[r(s_t, a_t) | s₀]`. -/
noncomputable def stateValue (P : ProbabilityTheory.Kernel (S × A) S) (r : S → A → ℝ)
    (γ : ℝ) (π : S → PMF A) (s₀ : S) : ℝ :=
  ∑' t : ℕ, γ ^ t * stepExpectedReward P r π t s₀

theorem stateValue_def (P : ProbabilityTheory.Kernel (S × A) S) (r : S → A → ℝ)
    (γ : ℝ) (π : S → PMF A) (s₀ : S) :
    stateValue P r γ π s₀ = ∑' t : ℕ, γ ^ t * stepExpectedReward P r π t s₀ := by rfl

/-- Infinite-horizon discounted state-action value function `Q_π(s₀, a₀)`. -/
noncomputable def actionValue (P : ProbabilityTheory.Kernel (S × A) S) (r : S → A → ℝ)
    (γ : ℝ) (π : S → PMF A) (s₀ : S) (a₀ : A) : ℝ :=
  r s₀ a₀ + γ * ∫ s₁ : S, stateValue P r γ π s₁ ∂(P (s₀, a₀))

theorem actionValue_def (P : ProbabilityTheory.Kernel (S × A) S) (r : S → A → ℝ)
    (γ : ℝ) (π : S → PMF A) (s₀ : S) (a₀ : A) :
    actionValue P r γ π s₀ a₀ =
      r s₀ a₀ + γ * ∫ s₁ : S, stateValue P r γ π s₁ ∂(P (s₀, a₀)) := by rfl

/-- Advantage function `A_π(s, a) = Q_π(s, a) - V_π(s)`. -/
noncomputable def advantage (P : ProbabilityTheory.Kernel (S × A) S) (r : S → A → ℝ)
    (γ : ℝ) (π : S → PMF A) (s : S) (a : A) : ℝ :=
  actionValue P r γ π s a - stateValue P r γ π s

theorem advantage_def (P : ProbabilityTheory.Kernel (S × A) S) (r : S → A → ℝ)
    (γ : ℝ) (π : S → PMF A) (s : S) (a : A) :
    advantage P r γ π s a = actionValue P r γ π s a - stateValue P r γ π s := by rfl

/-- Discounted state-action visitation measure `ν_π` on `S × A` from initial state
distribution `ρ`. -/
noncomputable def visitationMeasure (P : ProbabilityTheory.Kernel (S × A) S) (γ : ℝ)
    (ρ : Measure S) (π : S → PMF A) : Measure (S × A) :=
  Measure.sum (fun t : ℕ ↦
    ENNReal.ofReal ((1 - γ) * γ ^ t) • (ρ.bind (stateActionDist P π t)))

theorem visitationMeasure_def (P : ProbabilityTheory.Kernel (S × A) S) (γ : ℝ)
    (ρ : Measure S) (π : S → PMF A) :
    visitationMeasure P γ ρ π =
      Measure.sum (fun t : ℕ ↦
        ENNReal.ofReal ((1 - γ) * γ ^ t) • (ρ.bind (stateActionDist P π t))) := by rfl

/-- Expected discounted return `J(π) = ∫ s₀, V_π(s₀) ∂ρ` under initial state measure `ρ`. -/
noncomputable def expectedReturn (P : ProbabilityTheory.Kernel (S × A) S) (r : S → A → ℝ)
    (γ : ℝ) (ρ : Measure S) (π : S → PMF A) : ℝ :=
  ∫ s₀ : S, stateValue P r γ π s₀ ∂ρ

theorem expectedReturn_def (P : ProbabilityTheory.Kernel (S × A) S) (r : S → A → ℝ)
    (γ : ℝ) (ρ : Measure S) (π : S → PMF A) :
    expectedReturn P r γ ρ π = ∫ s₀ : S, stateValue P r γ π s₀ ∂ρ := by rfl

/-- Optimal expected discounted return `J⋆ = sup_π J(π)` across all measurable stationary
stochastic policies `π : S → PMF A`, returning `0` if the feasible return set is empty or
unbounded above. -/
noncomputable def optimalReturn (P : ProbabilityTheory.Kernel (S × A) S) (r : S → A → ℝ)
    (γ : ℝ) (ρ : Measure S) : ℝ :=
  let retSet := { J | ∃ (π : S → PMF A),
    (∀ a, Measurable (fun s ↦ (π s a).toReal)) ∧ J = expectedReturn P r γ ρ π }
  @ite ℝ (BddAbove retSet ∧ retSet.Nonempty) (Classical.propDecidable _) (sSup retSet) 0

theorem optimalReturn_def (P : ProbabilityTheory.Kernel (S × A) S) (r : S → A → ℝ)
    (γ : ℝ) (ρ : Measure S) :
    optimalReturn P r γ ρ =
      let retSet := { J | ∃ (π : S → PMF A),
        (∀ a, Measurable (fun s ↦ (π s a).toReal)) ∧ J = expectedReturn P r γ ρ π }
      @ite ℝ (BddAbove retSet ∧ retSet.Nonempty) (Classical.propDecidable _) (sSup retSet) 0 := by
  rfl

end MdpValueDefs

section MdpValues

variable {S A : Type*} [MeasurableSpace S] [Finite A] [MeasurableSpace A]
  [MeasurableSingletonClass A]

/-- Measurability of `stepExpectedReward P r π t` in the initial state `s₀`. -/
theorem measurable_stepExpectedReward (P : ProbabilityTheory.Kernel (S × A) S)
    {r : S → A → ℝ} (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) (t : ℕ) :
    Measurable (stepExpectedReward P r π t) := by
  let κ : ProbabilityTheory.Kernel S (S × A) :=
    ⟨stateActionDist P π t, measurable_stateActionDist P π hπ_meas t⟩
  exact ((measurable_uncurry_of_forall hr_meas).stronglyMeasurable.integral_kernel
    (κ := κ)).measurable

/-- Expected one-step reward lies in `[0, R]` when `0 ≤ r s a ≤ R`. -/
theorem stepExpectedReward_mem_Icc (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {R : ℝ}
    (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal))
    (t : ℕ) (s₀ : S) :
    0 ≤ stepExpectedReward P r π t s₀ ∧ stepExpectedReward P r π t s₀ ≤ R := by
  have : IsProbabilityMeasure (stateActionDist P π t s₀) :=
    isProbabilityMeasure_stateActionDist P π hπ_meas t s₀
  have hr_joint : Measurable (fun p : S × A ↦ r p.1 p.2) :=
    measurable_uncurry_of_forall hr_meas
  have hr_int : Integrable (fun p : S × A ↦ r p.1 p.2) (stateActionDist P π t s₀) := by
    refine Integrable.of_bound hr_joint.aestronglyMeasurable R
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (hr0 p.1 p.2)]
    exact hrR p.1 p.2
  refine ⟨?_, ?_⟩
  · exact integral_nonneg fun p ↦ hr0 p.1 p.2
  · calc stepExpectedReward P r π t s₀
        ≤ ∫ _ : S × A, R ∂(stateActionDist P π t s₀) :=
          integral_mono hr_int (integrable_const R) fun p ↦ hrR p.1 p.2
      _ = R := by simp

/-- Summability of the discounted expected step rewards for `0 ≤ γ < 1`. -/
theorem summable_discounted_stepReward (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) (s₀ : S) :
    Summable fun t : ℕ ↦ γ ^ t * stepExpectedReward P r π t s₀ := by
  refine Summable.of_nonneg_of_le (fun t ↦ ?_) (fun t ↦ ?_)
    ((summable_geometric_of_lt_one hγ0 hγ1).mul_right R)
  · exact mul_nonneg (pow_nonneg hγ0 t)
      (stepExpectedReward_mem_Icc P hr0 hrR hr_meas π hπ_meas t s₀).1
  · exact mul_le_mul_of_nonneg_left
      (stepExpectedReward_mem_Icc P hr0 hrR hr_meas π hπ_meas t s₀).2 (pow_nonneg hγ0 t)

/-- Measurability of `stateValue P r γ π` on `S` when `0 ≤ γ < 1` and `r s a ∈ [0, R]`. -/
theorem measurable_stateValue (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) :
    Measurable (stateValue P r γ π) := by
  have hpart : ∀ n : ℕ, Measurable fun s₀ : S ↦
      ∑ t ∈ Finset.range n, γ ^ t * stepExpectedReward P r π t s₀ := fun n ↦
    Finset.measurable_fun_sum _ fun t _ ↦
      (measurable_stepExpectedReward P hr_meas π hπ_meas t).const_mul (γ ^ t)
  have hlim : Filter.Tendsto
      (fun n s₀ ↦ ∑ t ∈ Finset.range n, γ ^ t * stepExpectedReward P r π t s₀)
      Filter.atTop (nhds (stateValue P r γ π)) := by
    rw [tendsto_pi_nhds]
    intro s₀
    have hs := summable_discounted_stepReward P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s₀
    exact hs.hasSum.tendsto_sum_nat
  exact measurable_of_tendsto_metrizable hpart hlim

/-- Measurability of `fun p : S × A ↦ actionValue P r γ π p.1 p.2` on `S × A`. -/
theorem measurable_actionValue (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) :
    Measurable (fun p : S × A ↦ actionValue P r γ π p.1 p.2) := by
  have hV := (measurable_stateValue P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas).stronglyMeasurable
  have hint : Measurable (fun p : S × A ↦ ∫ s₁ : S, stateValue P r γ π s₁ ∂(P p)) :=
    (hV.integral_kernel (κ := P)).measurable
  exact (measurable_uncurry_of_forall hr_meas).add (hint.const_mul γ)

/-- Measurability of `fun p : S × A ↦ advantage P r γ π p.1 p.2` on `S × A`. -/
theorem measurable_advantage (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) :
    Measurable (fun p : S × A ↦ advantage P r γ π p.1 p.2) := by
  have hQ := measurable_actionValue P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas
  have hV := measurable_stateValue P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas
  exact hQ.sub (hV.comp measurable_fst)

/-- Nonnegativity of `stateValue` under nonnegative bounded rewards and `0 ≤ γ < 1`. -/
theorem stateValue_nonneg (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) (s₀ : S) :
    0 ≤ stateValue P r γ π s₀ := by
  rw [stateValue_def]
  exact (summable_discounted_stepReward P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s₀).hasSum.nonneg
    fun t ↦ mul_nonneg (pow_nonneg hγ0 t)
      (stepExpectedReward_mem_Icc P hr0 hrR hr_meas π hπ_meas t s₀).1

/-- Upper bound `stateValue P r γ π s₀ ≤ R / (1 - γ)` for bounded rewards `r s a ∈ [0, R]`. -/
theorem stateValue_le (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) (s₀ : S) :
    stateValue P r γ π s₀ ≤ R / (1 - γ) := by
  have hsum := summable_discounted_stepReward P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s₀
  have hgeom : Summable fun t : ℕ ↦ γ ^ t * R :=
    (summable_geometric_of_lt_one hγ0 hγ1).mul_right R
  calc stateValue P r γ π s₀
      ≤ ∑' t : ℕ, γ ^ t * R := hsum.tsum_le_tsum (fun t ↦ mul_le_mul_of_nonneg_left
        (stepExpectedReward_mem_Icc P hr0 hrR hr_meas π hπ_meas t s₀).2 (pow_nonneg hγ0 t))
        hgeom
    _ = (∑' t : ℕ, γ ^ t) * R := tsum_mul_right
    _ = (1 - γ)⁻¹ * R := by rw [tsum_geometric_of_lt_one hγ0 hγ1]
    _ = R / (1 - γ) := by ring

/-- Nonnegativity of `actionValue` under nonnegative bounded rewards and `0 ≤ γ < 1`. -/
theorem actionValue_nonneg (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal))
    (s₀ : S) (a₀ : A) :
    0 ≤ actionValue P r γ π s₀ a₀ := by
  rw [actionValue_def]
  exact add_nonneg (hr0 s₀ a₀) (mul_nonneg hγ0 (integral_nonneg fun s₁ ↦
    stateValue_nonneg P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s₁))

/-- Upper bound `actionValue P r γ π s₀ a₀ ≤ R / (1 - γ)` for `r s a ∈ [0, R]`. -/
theorem actionValue_le (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal))
    (s₀ : S) (a₀ : A) :
    actionValue P r γ π s₀ a₀ ≤ R / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hV_meas := measurable_stateValue P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas
  have hV_int : Integrable (stateValue P r γ π) (P (s₀, a₀)) := by
    refine Integrable.of_bound hV_meas.aestronglyMeasurable (R / (1 - γ))
      (Filter.Eventually.of_forall fun s₁ ↦ ?_)
    rw [Real.norm_of_nonneg (stateValue_nonneg P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s₁)]
    exact stateValue_le P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s₁
  have hint : ∫ s₁ : S, stateValue P r γ π s₁ ∂(P (s₀, a₀)) ≤ R / (1 - γ) := by
    calc ∫ s₁ : S, stateValue P r γ π s₁ ∂(P (s₀, a₀))
        ≤ ∫ _ : S, (R / (1 - γ)) ∂(P (s₀, a₀)) :=
          integral_mono hV_int (integrable_const _) fun s₁ ↦
            stateValue_le P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s₁
      _ = R / (1 - γ) := by simp
  calc actionValue P r γ π s₀ a₀
      ≤ R + γ * (R / (1 - γ)) := add_le_add (hrR s₀ a₀) (mul_le_mul_of_nonneg_left hint hγ0)
    _ = R / (1 - γ) := by field_simp [h1γ.ne']; ring

/-- Bound `|A_π(s, a)| ≤ R / (1 - γ)` on the advantage function. -/
theorem abs_advantage_le (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal))
    (s : S) (a : A) :
    |advantage P r γ π s a| ≤ R / (1 - γ) := by
  have hV0 := stateValue_nonneg P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s
  have hV1 := stateValue_le P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s
  have hQ0 := actionValue_nonneg P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s a
  have hQ1 := actionValue_le P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s a
  rw [advantage_def, abs_le]
  constructor <;> linarith

end MdpValues

section MdpBellmanSums

variable {S A : Type*} [MeasurableSpace S] [Fintype A] [MeasurableSpace A]
  [MeasurableSingletonClass A]

/-- Expected one-step reward at `t = 0` equals `∑ a, π(a | s₀) * r(s₀, a)`. -/
theorem stepExpectedReward_zero (P : ProbabilityTheory.Kernel (S × A) S)
    {r : S → A → ℝ} (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) (s₀ : S) :
    stepExpectedReward P r π 0 s₀ = ∑ a : A, (π s₀ a).toReal * r s₀ a := by
  rw [stepExpectedReward_def, stateActionDist_def, stateDist_zero,
    Measure.dirac_bind (measurable_policyActionMeasure π hπ_meas)]
  rw [integral_policyActionMeasure π s₀ (measurable_uncurry_of_forall hr_meas).stronglyMeasurable]
  simp only [smul_eq_mul]

/-- First-step recursion for `stepExpectedReward P r π (t + 1) s₀`. -/
theorem stepExpectedReward_succ (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {R : ℝ}
    (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal))
    (t : ℕ) (s₀ : S) :
    stepExpectedReward P r π (t + 1) s₀ =
      ∑ a₀ : A, (π s₀ a₀).toReal *
        ∫ s₁ : S, stepExpectedReward P r π t s₁ ∂(P (s₀, a₀)) := by
  have hprob : IsProbabilityMeasure (stateActionDist P π (t + 1) s₀) :=
    isProbabilityMeasure_stateActionDist P π hπ_meas (t + 1) s₀
  have hr_joint : Measurable (fun p : S × A ↦ r p.1 p.2) :=
    measurable_uncurry_of_forall hr_meas
  have hr_int : Integrable (fun p : S × A ↦ r p.1 p.2)
      ((stepStateMeasure P π s₀).bind (stateActionDist P π t)) := by
    rw [← stateActionDist_succ_eq_first_step P π hπ_meas t s₀]
    refine Integrable.of_bound hr_joint.aestronglyMeasurable R
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (hr0 p.1 p.2)]
    exact hrR p.1 p.2
  have hstep_int : Integrable (stepExpectedReward P r π t) (stepStateMeasure P π s₀) :=
    Measure.integrable_integral_bind (measurable_stateActionDist P π hπ_meas t) hr_int
  calc stepExpectedReward P r π (t + 1) s₀
      = ∫ p : S × A, r p.1 p.2 ∂((stepStateMeasure P π s₀).bind (stateActionDist P π t)) := by
        rw [stepExpectedReward_def, stateActionDist_succ_eq_first_step P π hπ_meas t s₀]
    _ = ∫ s₁ : S, (∫ p : S × A, r p.1 p.2 ∂(stateActionDist P π t s₁))
          ∂(stepStateMeasure P π s₀) :=
        Measure.integral_bind (measurable_stateActionDist P π hπ_meas t).aemeasurable hr_int
    _ = ∫ s₁ : S, stepExpectedReward P r π t s₁ ∂(stepStateMeasure P π s₀) := rfl
    _ = ∑ a₀ : A, (π s₀ a₀).toReal *
          ∫ s₁ : S, stepExpectedReward P r π t s₁ ∂(P (s₀, a₀)) := by
        rw [integral_stepStateMeasure P π s₀ hstep_int]
        simp only [smul_eq_mul]

/-- Bellman expectation equation `V_π(s₀) = ∑ a₀, π(a₀ | s₀) * Q_π(s₀, a₀)` for `0 ≤ γ < 1` and
bounded measurable rewards `r s a ∈ [0, R]`. -/
theorem stateValue_eq_sum_actionValue (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) (s₀ : S) :
    stateValue P r γ π s₀ = ∑ a₀ : A, (π s₀ a₀).toReal * actionValue P r γ π s₀ a₀ := by
  rw [stateValue_def,
    (summable_discounted_stepReward P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s₀).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, stepExpectedReward_zero P hr_meas π hπ_meas s₀, pow_succ']
  have hterm : ∀ t : ℕ, γ * γ ^ t * stepExpectedReward P r π (t + 1) s₀ =
      ∑ a₀ : A, (π s₀ a₀).toReal *
        (γ * ∫ s₁ : S, (γ ^ t * stepExpectedReward P r π t s₁) ∂(P (s₀, a₀))) := by
    intro t
    rw [stepExpectedReward_succ P hr0 hrR hr_meas π hπ_meas t s₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
    rw [integral_const_mul]
    ring
  simp_rw [hterm]
  have hF_int : ∀ a₀ : A, ∀ t : ℕ,
      Integrable (fun s₁ : S ↦ γ ^ t * stepExpectedReward P r π t s₁) (P (s₀, a₀)) := by
    intro a₀ t
    refine Integrable.of_bound
      ((measurable_stepExpectedReward P hr_meas π hπ_meas t).const_mul (γ ^ t)).aestronglyMeasurable
      (γ ^ t * R) (Filter.Eventually.of_forall fun s₁ ↦ ?_)
    have hmem := stepExpectedReward_mem_Icc P hr0 hrR hr_meas π hπ_meas t s₁
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hγ0 t) hmem.1)]
    exact mul_le_mul_of_nonneg_left hmem.2 (pow_nonneg hγ0 t)
  have hF_sum : ∀ a₀ : A, Summable fun t : ℕ ↦
      ∫ s₁ : S, ‖γ ^ t * stepExpectedReward P r π t s₁‖ ∂(P (s₀, a₀)) := by
    intro a₀
    refine Summable.of_nonneg_of_le (fun t ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun t ↦ ?_) ((summable_geometric_of_lt_one hγ0 hγ1).mul_right R)
    calc ∫ s₁ : S, ‖γ ^ t * stepExpectedReward P r π t s₁‖ ∂(P (s₀, a₀))
        ≤ ∫ _ : S, (γ ^ t * R) ∂(P (s₀, a₀)) := by
          refine integral_mono (hF_int a₀ t).norm (integrable_const _) fun s₁ ↦ ?_
          have hmem := stepExpectedReward_mem_Icc P hr0 hrR hr_meas π hπ_meas t s₁
          rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hγ0 t) hmem.1)]
          exact mul_le_mul_of_nonneg_left hmem.2 (pow_nonneg hγ0 t)
      _ = γ ^ t * R := by simp
  have hsum_a : ∀ a₀ : A, Summable fun t : ℕ ↦ (π s₀ a₀).toReal *
      (γ * ∫ s₁ : S, (γ ^ t * stepExpectedReward P r π t s₁) ∂(P (s₀, a₀))) := by
    intro a₀
    refine Summable.mul_left _ (Summable.mul_left _ ?_)
    exact (hF_sum a₀).of_norm_bounded fun t ↦ norm_integral_le_integral_norm _
  rw [Summable.tsum_finsetSum (fun a₀ _ ↦ hsum_a a₀), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
  rw [tsum_mul_left, tsum_mul_left,
    integral_tsum_of_summable_integral_norm (hF_int a₀) (hF_sum a₀)]
  simp_rw [← stateValue_def]
  rw [actionValue_def]
  ring

/-- Policy-weighted expected advantage at every state is zero:
`∑ a, π(a | s) * A_π(s, a) = 0`. -/
theorem sum_policy_advantage_eq_zero (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) (s : S) :
    ∑ a : A, (π s a).toReal * advantage P r γ π s a = 0 := by
  simp_rw [advantage_def, mul_sub]
  rw [Finset.sum_sub_distrib,
    ← stateValue_eq_sum_actionValue P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s,
    ← Finset.sum_mul, sum_pmf_toReal, one_mul, sub_self]

end MdpBellmanSums

section MdpValues

variable {S A : Type*} [MeasurableSpace S] [Finite A] [MeasurableSpace A]
  [MeasurableSingletonClass A]

/-- Nonnegativity of `expectedReturn` under `r s a ∈ [0, R]` and `0 ≤ γ < 1`. -/
theorem expectedReturn_nonneg (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (ρ : Measure S) (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) :
    0 ≤ expectedReturn P r γ ρ π :=
  integral_nonneg fun s₀ ↦ stateValue_nonneg P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s₀

/-- Upper bound `expectedReturn P r γ ρ π ≤ R / (1 - γ)` under `r s a ∈ [0, R]`. -/
theorem expectedReturn_le (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) :
    expectedReturn P r γ ρ π ≤ R / (1 - γ) := by
  have hV_meas := measurable_stateValue P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas
  have hV_int : Integrable (stateValue P r γ π) ρ := by
    refine Integrable.of_bound hV_meas.aestronglyMeasurable (R / (1 - γ))
      (Filter.Eventually.of_forall fun s₀ ↦ ?_)
    rw [Real.norm_of_nonneg (stateValue_nonneg P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s₀)]
    exact stateValue_le P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s₀
  calc expectedReturn P r γ ρ π
      ≤ ∫ _ : S, (R / (1 - γ)) ∂ρ :=
        integral_mono hV_int (integrable_const _) fun s₀ ↦
          stateValue_le P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s₀
    _ = R / (1 - γ) := by simp

/-- Return suboptimality gap bound `J(π⋆) - J(π) ≤ R / (1 - γ)`. -/
theorem expectedReturn_sub_le (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (πStar π : S → PMF A) (hπStar_meas : ∀ a, Measurable (fun s ↦ (πStar s a).toReal))
    (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) :
    expectedReturn P r γ ρ πStar - expectedReturn P r γ ρ π ≤ R / (1 - γ) := by
  linarith [expectedReturn_le P hγ0 hγ1 hr0 hrR hr_meas ρ πStar hπStar_meas,
    expectedReturn_nonneg P hγ0 hγ1 hr0 hrR hr_meas ρ π hπ_meas]

/-- Every measurable policy's expected return is bounded above by `optimalReturn P r γ ρ`. -/
theorem expectedReturn_le_optimalReturn (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) :
    expectedReturn P r γ ρ π ≤ optimalReturn P r γ ρ := by
  rw [optimalReturn_def]
  set retSet := { J | ∃ (π' : S → PMF A),
    (∀ a, Measurable (fun s ↦ (π' s a).toReal)) ∧ J = expectedReturn P r γ ρ π' }
  have hbdd : BddAbove retSet := ⟨R / (1 - γ), by
    rintro _ ⟨π', hπ', rfl⟩
    exact expectedReturn_le P hγ0 hγ1 hr0 hrR hr_meas ρ π' hπ'⟩
  have hne : retSet.Nonempty := ⟨expectedReturn P r γ ρ π, π, hπ_meas, rfl⟩
  dsimp only
  split_ifs with hok
  · exact le_csSup hbdd ⟨π, hπ_meas, rfl⟩
  · exact absurd ⟨hbdd, hne⟩ hok

/-- `optimalReturn P r γ ρ ≤ R / (1 - γ)` whenever `[Nonempty A]` and `r s a ∈ [0, R]`. -/
theorem optimalReturn_le [Nonempty A] (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (ρ : Measure S) [IsProbabilityMeasure ρ] :
    optimalReturn P r γ ρ ≤ R / (1 - γ) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  rw [optimalReturn_def]
  set retSet := { J | ∃ (π' : S → PMF A),
    (∀ a, Measurable (fun s ↦ (π' s a).toReal)) ∧ J = expectedReturn P r γ ρ π' }
  have hbdd : BddAbove retSet := ⟨R / (1 - γ), by
    rintro _ ⟨π', hπ', rfl⟩
    exact expectedReturn_le P hγ0 hγ1 hr0 hrR hr_meas ρ π' hπ'⟩
  have hconst_meas : ∀ a, Measurable (fun _ : S ↦ (PMF.pure a₀ a).toReal) :=
    fun _ ↦ measurable_const
  have hne : retSet.Nonempty :=
    ⟨expectedReturn P r γ ρ (fun _ ↦ PMF.pure a₀), fun _ ↦ PMF.pure a₀, hconst_meas, rfl⟩
  dsimp only
  split_ifs with hok
  · refine csSup_le hne ?_
    rintro _ ⟨π', hπ', rfl⟩
    exact expectedReturn_le P hγ0 hγ1 hr0 hrR hr_meas ρ π' hπ'
  · exact absurd ⟨hbdd, hne⟩ hok

/-- Optimal suboptimality gap bound `J⋆ - J(π) ≤ R / (1 - γ)`. -/
theorem optimalReturn_sub_expectedReturn_le [Nonempty A]
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    {r : S → A → ℝ} {R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) :
    optimalReturn P r γ ρ - expectedReturn P r γ ρ π ≤ R / (1 - γ) := by
  linarith [optimalReturn_le P hγ0 hγ1 hr0 hrR hr_meas ρ,
    expectedReturn_nonneg P hγ0 hγ1 hr0 hrR hr_meas ρ π hπ_meas]

omit [MeasurableSingletonClass A] in
/-- The discounted visitation measure `visitationMeasure P γ ρ π` is a probability measure on
`S × A` for `0 ≤ γ < 1`. -/
theorem isProbabilityMeasure_visitationMeasure (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) :
    IsProbabilityMeasure (visitationMeasure P γ ρ π) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hprob_t : ∀ t : ℕ, IsProbabilityMeasure (ρ.bind (stateActionDist P π t)) := by
    intro t
    constructor
    rw [Measure.bind_apply MeasurableSet.univ
      (measurable_stateActionDist P π hπ_meas t).aemeasurable]
    have heq : (fun s₀ : S ↦ stateActionDist P π t s₀ Set.univ) = fun _ ↦ 1 := by
      funext s₀
      have : IsProbabilityMeasure (stateActionDist P π t s₀) :=
        isProbabilityMeasure_stateActionDist P π hπ_meas t s₀
      exact measure_univ
    simp [heq]
  constructor
  rw [visitationMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ t : ℕ, (ENNReal.ofReal ((1 - γ) * γ ^ t) •
      (ρ.bind (stateActionDist P π t))) Set.univ = ENNReal.ofReal ((1 - γ) * γ ^ t) := by
    intro t
    have := hprob_t t
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
  simp_rw [hterm]
  have hnonneg : ∀ t : ℕ, 0 ≤ (1 - γ) * γ ^ t :=
    fun t ↦ mul_nonneg h1γ.le (pow_nonneg hγ0 t)
  have hsum : Summable fun t : ℕ ↦ (1 - γ) * γ ^ t :=
    (summable_geometric_of_lt_one hγ0 hγ1).mul_left (1 - γ)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum, tsum_mul_left,
    tsum_geometric_of_lt_one hγ0 hγ1, mul_inv_cancel₀ h1γ.ne', ENNReal.ofReal_one]

omit [MeasurableSingletonClass A] in
/-- Total real mass of `visitationMeasure P γ ρ π` equals `1` for `0 ≤ γ < 1`. -/
theorem visitationMeasure_univ_toReal (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) :
    (visitationMeasure P γ ρ π Set.univ).toReal = 1 := by
  have := isProbabilityMeasure_visitationMeasure P hγ0 hγ1 ρ π hπ_meas
  simp

omit [MeasurableSingletonClass A] in
/-- Bochner integration against `visitationMeasure P γ ρ π` for any bounded strongly measurable
function `f : S × A → E`. -/
theorem integral_visitationMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal))
    {f : S × A → E} (hf_meas : StronglyMeasurable f) {C : ℝ} (hf_bound : ∀ p, ‖f p‖ ≤ C) :
    ∫ p, f p ∂(visitationMeasure P γ ρ π) =
      (1 - γ) • ∑' t : ℕ, γ ^ t • ∫ s₀, (∫ p, f p ∂(stateActionDist P π t s₀)) ∂ρ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hprob_ν : IsProbabilityMeasure (visitationMeasure P γ ρ π) :=
    isProbabilityMeasure_visitationMeasure P hγ0 hγ1 ρ π hπ_meas
  have hf_int : Integrable f (visitationMeasure P γ ρ π) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable C (Filter.Eventually.of_forall hf_bound)
  have hprob_t : ∀ t : ℕ, IsProbabilityMeasure (ρ.bind (stateActionDist P π t)) := by
    intro t
    constructor
    rw [Measure.bind_apply MeasurableSet.univ
      (measurable_stateActionDist P π hπ_meas t).aemeasurable]
    have heq : (fun s₀ : S ↦ stateActionDist P π t s₀ Set.univ) = fun _ ↦ 1 := by
      funext s₀
      have : IsProbabilityMeasure (stateActionDist P π t s₀) :=
        isProbabilityMeasure_stateActionDist P π hπ_meas t s₀
      exact measure_univ
    simp [heq]
  have hf_t : ∀ t : ℕ, ∫ p, f p ∂(ρ.bind (stateActionDist P π t)) =
      ∫ s₀, (∫ p, f p ∂(stateActionDist P π t s₀)) ∂ρ := by
    intro t
    have := hprob_t t
    have h_int_t : Integrable f (ρ.bind (stateActionDist P π t)) :=
      Integrable.of_bound hf_meas.aestronglyMeasurable C (Filter.Eventually.of_forall hf_bound)
    exact Measure.integral_bind (measurable_stateActionDist P π hπ_meas t).aemeasurable h_int_t
  have hsum : Summable fun t : ℕ ↦ γ ^ t • ∫ s₀, (∫ p, f p ∂(stateActionDist P π t s₀)) ∂ρ := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ0 hγ1).mul_right (max C 0))
      fun t ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hγ0 t)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 t)
    calc ‖∫ s₀, (∫ p, f p ∂(stateActionDist P π t s₀)) ∂ρ‖
        ≤ (max C 0) * ρ.real Set.univ := by
          refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun s₀ ↦ ?_)
          have : IsProbabilityMeasure (stateActionDist P π t s₀) :=
            isProbabilityMeasure_stateActionDist P π hπ_meas t s₀
          calc ‖∫ p, f p ∂(stateActionDist P π t s₀)‖
              ≤ (max C 0) * (stateActionDist P π t s₀).real Set.univ :=
                norm_integral_le_of_norm_le_const
                  (Filter.Eventually.of_forall fun p ↦ (hf_bound p).trans (le_max_left C 0))
            _ = max C 0 := by simp
      _ = max C 0 := by simp
  rw [visitationMeasure_def, integral_sum_measure hf_int]
  have hterm : ∀ t : ℕ, ∫ p, f p ∂(ENNReal.ofReal ((1 - γ) * γ ^ t) •
      (ρ.bind (stateActionDist P π t))) =
      (1 - γ) • (γ ^ t • ∫ s₀, (∫ p, f p ∂(stateActionDist P π t s₀)) ∂ρ) := by
    intro t
    rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg h1γ.le (pow_nonneg hγ0 t)),
      hf_t t, mul_smul]
  simp_rw [hterm]
  exact hsum.tsum_const_smul (1 - γ)

omit [MeasurableSingletonClass A] in
/-- Scalar real specialization of `integral_visitationMeasure` for bounded measurable
`f : S × A → ℝ`. -/
theorem integral_visitationMeasure_real (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal))
    {f : S × A → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bound : ∀ p, |f p| ≤ C) :
    ∫ p, f p ∂(visitationMeasure P γ ρ π) =
      (1 - γ) * ∑' t : ℕ, γ ^ t * ∫ s₀, (∫ p, f p ∂(stateActionDist P π t s₀)) ∂ρ := by
  simpa only [smul_eq_mul] using
    integral_visitationMeasure P hγ0 hγ1 ρ π hπ_meas hf_meas.stronglyMeasurable hf_bound

/-- Kakade-Langford performance difference lemma on an arbitrary measurable state space:
`J(π') - J(π) = (1 - γ)⁻¹ * ∫ p, A_π(p.1, p.2) ∂ν_{π'}`. -/
theorem expectedReturn_sub_eq_visitation_advantage (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (π' π : S → PMF A) (hπ'_meas : ∀ a, Measurable (fun s ↦ (π' s a).toReal))
    (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) :
    expectedReturn P r γ ρ π' - expectedReturn P r γ ρ π =
      (1 - γ)⁻¹ *
        ∫ p : S × A, advantage P r γ π p.1 p.2 ∂(visitationMeasure P γ ρ π') := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hV_meas : Measurable (stateValue P r γ π) :=
    measurable_stateValue P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas
  have hV'_meas : Measurable (stateValue P r γ π') :=
    measurable_stateValue P hγ0 hγ1 hr0 hrR hr_meas π' hπ'_meas
  have hQ_meas : Measurable (fun p : S × A ↦ actionValue P r γ π p.1 p.2) :=
    measurable_actionValue P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas
  have hA_meas : Measurable (fun p : S × A ↦ advantage P r γ π p.1 p.2) :=
    measurable_advantage P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas
  have hr_joint : Measurable (fun p : S × A ↦ r p.1 p.2) :=
    measurable_uncurry_of_forall hr_meas
  have hs0 : ∀ s₀ : S, stateValue P r γ π' s₀ - stateValue P r γ π s₀ =
      ∑' t : ℕ, γ ^ t *
        ∫ p : S × A, advantage P r γ π p.1 p.2 ∂(stateActionDist P π' t s₀) := by
    intro s₀
    let v : ℕ → ℝ := fun t ↦ ∫ s : S, stateValue P r γ π s ∂(stateDist P π' t s₀)
    have hv0 : v 0 = stateValue P r γ π s₀ := by
      dsimp only [v]
      rw [stateDist_zero, integral_dirac' _ _ hV_meas.stronglyMeasurable]
    have hv_nonneg : ∀ t, 0 ≤ v t := fun t ↦
      integral_nonneg fun s ↦ stateValue_nonneg P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s
    have hV_int_dist : ∀ t : ℕ, Integrable (stateValue P r γ π) (stateDist P π' t s₀) := by
      intro t
      have : IsProbabilityMeasure (stateDist P π' t s₀) :=
        isProbabilityMeasure_stateDist P π' hπ'_meas t s₀
      refine Integrable.of_bound hV_meas.aestronglyMeasurable (R / (1 - γ))
        (Filter.Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_of_nonneg (stateValue_nonneg P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s)]
      exact stateValue_le P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s
    have hv_le : ∀ t, v t ≤ R / (1 - γ) := by
      intro t
      have : IsProbabilityMeasure (stateDist P π' t s₀) :=
        isProbabilityMeasure_stateDist P π' hπ'_meas t s₀
      calc v t ≤ ∫ _ : S, (R / (1 - γ)) ∂(stateDist P π' t s₀) :=
            integral_mono (hV_int_dist t) (integrable_const _) fun s ↦
              stateValue_le P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s
        _ = R / (1 - γ) := by simp
    have hsum_v : Summable fun t : ℕ ↦ γ ^ t * v t := by
      refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hγ0 t) (hv_nonneg t))
        (fun t ↦ mul_le_mul_of_nonneg_left (hv_le t) (pow_nonneg hγ0 t))
        ((summable_geometric_of_lt_one hγ0 hγ1).mul_right (R / (1 - γ)))
    have hstep_id : ∀ t : ℕ,
        ∫ p : S × A, advantage P r γ π p.1 p.2 ∂(stateActionDist P π' t s₀) =
          stepExpectedReward P r π' t s₀ + γ * v (t + 1) - v t := by
      intro t
      have hprob_t : IsProbabilityMeasure (stateActionDist P π' t s₀) :=
        isProbabilityMeasure_stateActionDist P π' hπ'_meas t s₀
      have hQ_int : Integrable (fun p : S × A ↦ actionValue P r γ π p.1 p.2)
          (stateActionDist P π' t s₀) := by
        refine Integrable.of_bound hQ_meas.aestronglyMeasurable (R / (1 - γ))
          (Filter.Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (actionValue_nonneg P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas p.1 p.2)]
        exact actionValue_le P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas p.1 p.2
      have hV1_int : Integrable (fun p : S × A ↦ stateValue P r γ π p.1)
          (stateActionDist P π' t s₀) := by
        refine Integrable.of_bound (hV_meas.comp measurable_fst).aestronglyMeasurable
          (R / (1 - γ)) (Filter.Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (stateValue_nonneg P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas p.1)]
        exact stateValue_le P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas p.1
      have hr_int : Integrable (fun p : S × A ↦ r p.1 p.2) (stateActionDist P π' t s₀) := by
        refine Integrable.of_bound hr_joint.aestronglyMeasurable R
          (Filter.Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (hr0 p.1 p.2)]
        exact hrR p.1 p.2
      have hkern_meas :
          Measurable (fun p : S × A ↦ ∫ s₁ : S, stateValue P r γ π s₁ ∂(P (p.1, p.2))) :=
        (hV_meas.stronglyMeasurable.integral_kernel (κ := P)).measurable
      have hkern_int : Integrable (fun p : S × A ↦
          γ * ∫ s₁ : S, stateValue P r γ π s₁ ∂(P (p.1, p.2))) (stateActionDist P π' t s₀) := by
        refine Integrable.of_bound (hkern_meas.const_mul γ).aestronglyMeasurable
          (γ * (R / (1 - γ))) (Filter.Eventually.of_forall fun p ↦ ?_)
        have h_nn : 0 ≤ ∫ s₁ : S, stateValue P r γ π s₁ ∂(P (p.1, p.2)) :=
          integral_nonneg fun s₁ ↦ stateValue_nonneg P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s₁
        have hp_int : Integrable (stateValue P r γ π) (P (p.1, p.2)) := by
          refine Integrable.of_bound hV_meas.aestronglyMeasurable (R / (1 - γ))
            (Filter.Eventually.of_forall fun s₁ ↦ ?_)
          rw [Real.norm_of_nonneg (stateValue_nonneg P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s₁)]
          exact stateValue_le P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s₁
        have h_le : ∫ s₁ : S, stateValue P r γ π s₁ ∂(P (p.1, p.2)) ≤ R / (1 - γ) := by
          calc ∫ s₁ : S, stateValue P r γ π s₁ ∂(P (p.1, p.2))
              ≤ ∫ _ : S, (R / (1 - γ)) ∂(P (p.1, p.2)) :=
                integral_mono hp_int (integrable_const _) fun s₁ ↦
                  stateValue_le P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s₁
            _ = R / (1 - γ) := by simp
        rw [Real.norm_of_nonneg (mul_nonneg hγ0 h_nn)]
        exact mul_le_mul_of_nonneg_left h_le hγ0
      have hnext : ∫ p : S × A, (γ * ∫ s₁ : S, stateValue P r γ π s₁ ∂(P (p.1, p.2)))
          ∂(stateActionDist P π' t s₀) = γ * v (t + 1) := by
        rw [integral_const_mul]
        congr 1
        have hbind_int : Integrable (stateValue P r γ π)
            ((stateActionDist P π' t s₀).bind P) := by
          rw [← stateDist_succ_eq_bind_kernel P π' hπ'_meas t s₀]
          exact hV_int_dist (t + 1)
        change ∫ p : S × A, (∫ s₁ : S, stateValue P r γ π s₁ ∂(P p))
          ∂(stateActionDist P π' t s₀) = v (t + 1)
        rw [← Measure.integral_bind P.aemeasurable hbind_int,
          ← stateDist_succ_eq_bind_kernel P π' hπ'_meas t s₀]
      have hcurr : ∫ p : S × A, stateValue P r γ π p.1 ∂(stateActionDist P π' t s₀) = v t := by
        have : Fintype A := Fintype.ofFinite A
        have hV1_sm : StronglyMeasurable (fun p : S × A ↦ stateValue P r γ π p.1) :=
          (hV_meas.comp measurable_fst).stronglyMeasurable
        rw [integral_stateActionDist P π' hπ'_meas t s₀ hV1_sm hV1_int]
        refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
        simp only [smul_eq_mul, ← Finset.sum_mul, sum_pmf_toReal, one_mul]
      simp_rw [advantage_def]
      rw [integral_sub hQ_int hV1_int]
      simp_rw [actionValue_def]
      rw [integral_add hr_int hkern_int, ← stepExpectedReward_def, hnext, hcurr]
    simp_rw [hstep_id]
    have hsum_r := summable_discounted_stepReward P hγ0 hγ1 hr0 hrR hr_meas π' hπ'_meas s₀
    have hsum_v1 : Summable fun t : ℕ ↦ γ ^ t * (γ * v (t + 1)) := by
      have h1 := (summable_nat_add_iff 1).mpr hsum_v
      exact h1.congr fun t ↦ by simp [pow_succ']; ring
    have htsum_v := hsum_v.tsum_eq_zero_add
    simp only [pow_zero, one_mul] at htsum_v
    have hshift : (∑' t : ℕ, γ ^ t * (γ * v (t + 1))) = ∑' t : ℕ, γ ^ (t + 1) * v (t + 1) :=
      tsum_congr fun t ↦ by rw [pow_succ']; ring
    have hsplit : ∀ t : ℕ, γ ^ t * (stepExpectedReward P r π' t s₀ + γ * v (t + 1) - v t) =
        (γ ^ t * stepExpectedReward P r π' t s₀ + γ ^ t * (γ * v (t + 1))) - γ ^ t * v t := by
      intro t; ring
    simp_rw [hsplit]
    rw [(hsum_r.add hsum_v1).tsum_sub hsum_v, hsum_r.tsum_add hsum_v1, hshift, ← stateValue_def]
    linarith [hv0]
  have hV'_int : Integrable (stateValue P r γ π') ρ := by
    refine Integrable.of_bound hV'_meas.aestronglyMeasurable (R / (1 - γ))
      (Filter.Eventually.of_forall fun s₀ ↦ ?_)
    rw [Real.norm_of_nonneg (stateValue_nonneg P hγ0 hγ1 hr0 hrR hr_meas π' hπ'_meas s₀)]
    exact stateValue_le P hγ0 hγ1 hr0 hrR hr_meas π' hπ'_meas s₀
  have hV_int : Integrable (stateValue P r γ π) ρ := by
    refine Integrable.of_bound hV_meas.aestronglyMeasurable (R / (1 - γ))
      (Filter.Eventually.of_forall fun s₀ ↦ ?_)
    rw [Real.norm_of_nonneg (stateValue_nonneg P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s₀)]
    exact stateValue_le P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s₀
  have hG_meas : ∀ t : ℕ, Measurable fun s₀ : S ↦
      γ ^ t * ∫ p : S × A, advantage P r γ π p.1 p.2 ∂(stateActionDist P π' t s₀) := by
    intro t
    let κ : ProbabilityTheory.Kernel S (S × A) :=
      ⟨stateActionDist P π' t, measurable_stateActionDist P π' hπ'_meas t⟩
    exact (hA_meas.stronglyMeasurable.integral_kernel (κ := κ)).measurable.const_mul (γ ^ t)
  have hG_bound : ∀ t : ℕ, ∀ s₀ : S,
      ‖γ ^ t * ∫ p : S × A, advantage P r γ π p.1 p.2 ∂(stateActionDist P π' t s₀)‖ ≤
        γ ^ t * (R / (1 - γ)) := by
    intro t s₀
    have : IsProbabilityMeasure (stateActionDist P π' t s₀) :=
      isProbabilityMeasure_stateActionDist P π' hπ'_meas t s₀
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hγ0 t)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 t)
    calc ‖∫ p : S × A, advantage P r γ π p.1 p.2 ∂(stateActionDist P π' t s₀)‖
        ≤ (R / (1 - γ)) * (stateActionDist P π' t s₀).real Set.univ :=
          norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun p ↦
            abs_advantage_le P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas p.1 p.2)
      _ = R / (1 - γ) := by simp
  have hG_int : ∀ t : ℕ, Integrable (fun s₀ : S ↦
      γ ^ t * ∫ p : S × A, advantage P r γ π p.1 p.2 ∂(stateActionDist P π' t s₀)) ρ :=
    fun t ↦ Integrable.of_bound (hG_meas t).aestronglyMeasurable (γ ^ t * (R / (1 - γ)))
      (Filter.Eventually.of_forall (hG_bound t))
  have hG_sum : Summable fun t : ℕ ↦
      ∫ s₀ : S, ‖γ ^ t * ∫ p : S × A, advantage P r γ π p.1 p.2
        ∂(stateActionDist P π' t s₀)‖ ∂ρ := by
    refine Summable.of_nonneg_of_le (fun t ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun t ↦ ?_) ((summable_geometric_of_lt_one hγ0 hγ1).mul_right (R / (1 - γ)))
    calc ∫ s₀ : S, ‖γ ^ t * ∫ p : S × A, advantage P r γ π p.1 p.2
            ∂(stateActionDist P π' t s₀)‖ ∂ρ
        ≤ ∫ _ : S, (γ ^ t * (R / (1 - γ))) ∂ρ :=
          integral_mono (hG_int t).norm (integrable_const _) (hG_bound t)
      _ = γ ^ t * (R / (1 - γ)) := by simp
  have hvis := integral_visitationMeasure_real P hγ0 hγ1 ρ π' hπ'_meas hA_meas
    (fun p ↦ abs_advantage_le P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas p.1 p.2)
  rw [expectedReturn_def, expectedReturn_def, ← integral_sub hV'_int hV_int]
  simp_rw [hs0]
  rw [← integral_tsum_of_summable_integral_norm hG_int hG_sum]
  simp_rw [integral_const_mul]
  rw [hvis, ← mul_assoc, inv_mul_cancel₀ h1γ.ne', one_mul]

end MdpValues

end Papers.arxiv_2310_19807
