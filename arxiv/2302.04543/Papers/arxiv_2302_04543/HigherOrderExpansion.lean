module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Janković, Jean-Gabriel Hartmann,
   Mario Ruben, Paul-Antoine Hervieux, "Noisy Qudit vs Multiple Qubits : Conditions on Gate
   Efficiency for Enhancing Fidelity", arXiv:2302.04543 (v1), https://arxiv.org/abs/2302.04543,
   DOI: https://doi.org/10.1038/s41534-024-00829-6. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04543.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Higher-Order Perturbative Lindblad Expansion and Source Discrepancy Witnesses

Formalization of Appendix B.2 and compiled-source discrepancy counterexamples and repairs for
`arXiv:2302.04543v1` (Janković, Hartmann, Ruben, Hervieux, *Noisy Qudit vs Multiple Qubits :
Conditions on Gate Efficiency for Enhancing Fidelity*) inside `Papers.arxiv_2302_04543` under
standard Lean axioms.

## Main declarations

* `rhoDiagTerm`, `hasSum_expLindbladPropagator_zero_ham`, `expLindbladPropagator_zero_ham_tsum`,
  `expLindbladPropagator_zero_ham_tsum_succ`: exact diagonal exponential series
  `\rho(t) = \rho_0 + \sum_{k \ge 1} (\gamma t)^k \frac{1}{k!} \mathcal{D}_L^k[\rho_0]` when
  `H = 0`.
* `rhoTarget`, `rhoPerturb11`, `rhoPerturb12`, `rhoPerturb12Deriv`, `rhoPerturb22`,
  `rhoPerturb13`, `rhoPerturb13Deriv`, `two_smul_rhoPerturb12_eq`, `two_smul_rhoPerturb22_eq`,
  `three_smul_rhoPerturb13_eq`: interaction-frame bivariate perturbative ODE recurrences and
  closed-form coefficients.
* `rhoApprox`, `hasDerivAt_rhoApprox_sub_lindbladGenerator`,
  `expLindbladPropagator_sub_rhoApprox_bound`,
  `expLindbladPropagator_sub_rhoApprox_order_five_bound`: truncated fifth-order residual
  cancellation of all `(\gamma^l t^k)` terms with `l + k ≤ 4` and Duhamel error bound
  `O(\gamma t^4 + \gamma^2 t^3 + \gamma^3 t^2)`.
* `erratum_rho22_paper_formula_ne`, `erratum_rho22_repair`,
  `erratum_rho12_paper_formula_ne`, `erratum_rho12_repair`,
  `erratum_weingarten_sq_ne`, `erratum_weingarten_normSq_repair`: explicit `Fin 2` real-carrier
  counterexamples and sharp repairs for the three compiled-source discrepancies in Appendix B.2
  and Appendix A.4.
-/

public section

noncomputable section

open MeasureTheory NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace Papers.arxiv_2302_04543

/-! ### 1. Vanishing-Hamiltonian exponential series -/

section ZeroHamiltonianSeries

variable {d : Type*} [Fintype d]

/-- Diagonal `k`-th order coefficient `\rho_{kk} = \frac{1}{k!} \mathcal{D}_L^k[\rho_0]` in the
vanishing-Hamiltonian Lindblad exponential series. -/
def rhoDiagTerm (L ρ₀ : Matrix d d ℂ) (k : ℕ) : Matrix d d ℂ :=
  ((Nat.factorial k : ℝ)⁻¹ : ℂ) • ((dissipatorOp L ^ k) ρ₀)

/-- Definitional expansion of `rhoDiagTerm`. -/
theorem rhoDiagTerm_def (L ρ₀ : Matrix d d ℂ) (k : ℕ) :
    rhoDiagTerm L ρ₀ k = ((Nat.factorial k : ℝ)⁻¹ : ℂ) • ((dissipatorOp L ^ k) ρ₀) := by rfl

/-- Zeroth diagonal term equals the initial state `\rho_0`. -/
@[simp]
theorem rhoDiagTerm_zero (L ρ₀ : Matrix d d ℂ) : rhoDiagTerm L ρ₀ 0 = ρ₀ := by
  simp [rhoDiagTerm_def]

/-- Inductive recurrence `\rho_{k+1,k+1} = \frac{1}{k+1} \mathcal{D}_L[\rho_{kk}]`. -/
theorem rhoDiagTerm_succ (L ρ₀ : Matrix d d ℂ) (k : ℕ) :
    rhoDiagTerm L ρ₀ (k + 1) = ((k + 1 : ℂ)⁻¹) • dissipatorTerm L (rhoDiagTerm L ρ₀ k) := by
  rw [rhoDiagTerm_def, rhoDiagTerm_def, pow_succ', mul_apply_eq_comp, dissipatorOp_apply]
  have hlin : dissipatorTerm L (((Nat.factorial k : ℝ)⁻¹ : ℂ) • (dissipatorOp L ^ k) ρ₀) =
      ((Nat.factorial k : ℝ)⁻¹ : ℂ) • dissipatorTerm L ((dissipatorOp L ^ k) ρ₀) := by
    rw [← dissipatorOp_apply, map_smul, dissipatorOp_apply]
  rw [hlin, smul_smul, Nat.factorial_succ, Nat.cast_mul, Complex.ofReal_mul, mul_inv]
  push_cast
  ring_nf

private lemma dissipatorOp_toCLM_pow_apply (L ρ₀ : Matrix d d ℂ) (k : ℕ) :
    ((dissipatorOp L).toContinuousLinearMap ^ k) ρ₀ = (dissipatorOp L ^ k) ρ₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      LinearMap.coe_toContinuousLinearMap', ih]

variable [DecidableEq d]

/-- Convergent exponential series for `expLindbladPropagator 0 γ L t ρ₀`:
`\sum_{k=0}^{\infty} (\gamma t)^k \rho_{kk}`. -/
theorem hasSum_expLindbladPropagator_zero_ham (L ρ₀ : Matrix d d ℂ) (γ t : ℝ) :
    HasSum (fun k : ℕ ↦ ((γ * t) ^ k : ℂ) • rhoDiagTerm L ρ₀ k)
      (expLindbladPropagator 0 γ L t ρ₀) := by
  let Ψ : Matrix d d ℂ →L[ℂ] Matrix d d ℂ := (dissipatorOp L).toContinuousLinearMap
  have hgen : (t • lindbladGenerator 0 γ L).toContinuousLinearMap = (γ * t) • Ψ := by
    ext1 X
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply,
      lindbladGenerator_apply, hamiltonianMap_zero, LinearMap.zero_apply, zero_add,
      dissipatorOp_apply, smul_apply, Ψ]
    rw [← smul_one_smul ℂ t _, ← smul_one_smul ℂ (γ * t) _, Complex.real_smul,
      Complex.real_smul, mul_one, mul_one, smul_smul, mul_comm (t : ℂ) (γ : ℂ),
      ← Complex.ofReal_mul]
  have hprop : (NormedSpace.exp ((γ * t) • Ψ)) ρ₀ = expLindbladPropagator 0 γ L t ρ₀ := by
    rw [expLindbladPropagator_def, expLinearMap_def, hgen]
    rfl
  let ev : (Matrix d d ℂ →L[ℂ] Matrix d d ℂ) →L[ℂ] Matrix d d ℂ :=
    ContinuousLinearMap.apply ℂ (Matrix d d ℂ) ρ₀
  have hser := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((γ * t) • Ψ)).map
    ev.toAddMonoidHom ev.continuous
  change HasSum (fun n : ℕ ↦ ((n.factorial⁻¹ : ℝ) • ((γ * t) • Ψ) ^ n) ρ₀)
    ((NormedSpace.exp ((γ * t) • Ψ)) ρ₀) at hser
  rw [hprop] at hser
  refine hser.congr_fun fun k ↦ ?_
  simp only [smul_apply, smul_pow, Ψ, dissipatorOp_toCLM_pow_apply, rhoDiagTerm_def]
  rw [← smul_one_smul ℂ (k.factorial⁻¹ : ℝ) _, ← smul_one_smul ℂ ((γ * t) ^ k) _,
    Complex.real_smul, Complex.real_smul, mul_one, mul_one, smul_smul, smul_smul, mul_comm]
  push_cast
  rfl

/-- `tsum` expansion of the vanishing-Hamiltonian Lindblad propagator. -/
theorem expLindbladPropagator_zero_ham_tsum (L ρ₀ : Matrix d d ℂ) (γ t : ℝ) :
    expLindbladPropagator 0 γ L t ρ₀ =
      ∑' k : ℕ, ((γ * t) ^ k : ℂ) • rhoDiagTerm L ρ₀ k :=
  (hasSum_expLindbladPropagator_zero_ham L ρ₀ γ t).tsum_eq.symm

/-- Separated `k = 0` and `k ≥ 1` expansion of the vanishing-Hamiltonian Lindblad propagator:
`\rho(t) = \rho_0 + \sum_{k=0}^\infty (\gamma t)^{k+1} \rho_{k+1,k+1}`. -/
theorem expLindbladPropagator_zero_ham_tsum_succ (L ρ₀ : Matrix d d ℂ) (γ t : ℝ) :
    expLindbladPropagator 0 γ L t ρ₀ =
      ρ₀ + ∑' k : ℕ, ((γ * t) ^ (k + 1) : ℂ) • rhoDiagTerm L ρ₀ (k + 1) := by
  have hs := (hasSum_expLindbladPropagator_zero_ham L ρ₀ γ t).summable
  rw [expLindbladPropagator_zero_ham_tsum, hs.tsum_eq_zero_add]
  simp

end ZeroHamiltonianSeries

/-! ### 2. Bivariate perturbative ODE recurrences and `O(\gamma^l t^k)_{l+k \ge 5}` bound -/

section BivariatePerturbativeExpansion

variable {d : Type*} [Fintype d]

private def commOp (H : Matrix d d ℂ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun X := H * X - X * H
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, ← smul_sub]

private lemma commOp_apply (H X : Matrix d d ℂ) : commOp H X = H * X - X * H := by rfl

private lemma hamiltonianMap_eq_neg_I_smul_commOp (H : Matrix d d ℂ) :
    hamiltonianMap H = (-Complex.I) • commOp H := by
  ext1 X
  simp [hamiltonianMap_apply, commOp_apply]

variable [DecidableEq d]

/-- Unperturbed unitary target trajectory `\rho^*(t) = U(t) \rho_0 U(t)^\dagger`. -/
def rhoTarget (H ρ₀ : Matrix d d ℂ) (t : ℝ) : Matrix d d ℂ :=
  Matrix.unitaryChannel (unitaryEvol H t) ρ₀

/-- Definitional expansion of `rhoTarget`. -/
theorem rhoTarget_def (H ρ₀ : Matrix d d ℂ) (t : ℝ) :
    rhoTarget H ρ₀ t = Matrix.unitaryChannel (unitaryEvol H t) ρ₀ := by rfl

/-- At `t = 0`, `rhoTarget H ρ₀ 0 = ρ₀`. -/
@[simp]
theorem rhoTarget_zero (H ρ₀ : Matrix d d ℂ) : rhoTarget H ρ₀ 0 = ρ₀ := by
  simp [rhoTarget_def, Matrix.unitaryChannel_apply]

/-- Unitary von Neumann ODE for `rhoTarget` when `H` is Hermitian. -/
theorem hasDerivAt_rhoTarget {H : Matrix d d ℂ} (hH : H.IsHermitian) (ρ₀ : Matrix d d ℂ)
    (t : ℝ) :
    HasDerivAt (rhoTarget H ρ₀) (hamiltonianMap H (rhoTarget H ρ₀ t)) t := by
  have heq : (fun s : ℝ ↦ expLinearMap (s • hamiltonianMap H) ρ₀) = rhoTarget H ρ₀ := by
    funext s
    rw [rhoTarget_def, expLinearMap_hamiltonianMap_eq_unitaryChannel hH s]
  have hd := hasDerivAt_expLinearMap (hamiltonianMap H) ρ₀ t
  have hpt : expLinearMap (t • hamiltonianMap H) ρ₀ = rhoTarget H ρ₀ t := congrFun heq t
  rw [heq, hpt] at hd
  exact hd

private lemma hasDerivAt_linearMap_rhoTarget {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Φ (rhoTarget H ρ₀ s))
      (Φ (hamiltonianMap H (rhoTarget H ρ₀ t))) t :=
  (Φ.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_rhoTarget hH ρ₀ t)

/-- First-order `(1, 1)` perturbative coefficient `\rho_{11}(t) = \mathcal{D}_L[\rho^*(t)]`. -/
def rhoPerturb11 (H L ρ₀ : Matrix d d ℂ) (t : ℝ) : Matrix d d ℂ :=
  dissipatorTerm L (rhoTarget H ρ₀ t)

/-- Definitional expansion of `rhoPerturb11`. -/
theorem rhoPerturb11_def (H L ρ₀ : Matrix d d ℂ) (t : ℝ) :
    rhoPerturb11 H L ρ₀ t = dissipatorTerm L (rhoTarget H ρ₀ t) := by rfl

/-- At `t = 0`, `rhoPerturb11 H L ρ₀ 0 = dissipatorTerm L ρ₀`. -/
@[simp]
theorem rhoPerturb11_zero (H L ρ₀ : Matrix d d ℂ) :
    rhoPerturb11 H L ρ₀ 0 = dissipatorTerm L ρ₀ := by
  simp [rhoPerturb11_def]

/-- Relation between `rhoPerturb11` and the Kraus perturbation `-krausPerturbationM`. -/
theorem rhoPerturb11_eq_neg_krausPerturbationM (H L ρ₀ : Matrix d d ℂ) (t : ℝ) :
    rhoPerturb11 H L ρ₀ t = -krausPerturbationM L (rhoTarget H ρ₀ t) := by
  rw [rhoPerturb11_def, krausPerturbationM_eq_neg_dissipatorTerm, neg_neg]

/-- Time derivative of `rhoPerturb11` for Hermitian `H`. -/
theorem hasDerivAt_rhoPerturb11 {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (L ρ₀ : Matrix d d ℂ) (t : ℝ) :
    HasDerivAt (rhoPerturb11 H L ρ₀)
      (dissipatorTerm L (hamiltonianMap H (rhoTarget H ρ₀ t))) t := by
  have hd := hasDerivAt_linearMap_rhoTarget hH (dissipatorOp L) ρ₀ t
  have heq : (fun s : ℝ ↦ (dissipatorOp L) (rhoTarget H ρ₀ s)) = rhoPerturb11 H L ρ₀ := by
    funext s
    rw [dissipatorOp_apply, rhoPerturb11_def]
  rw [heq, dissipatorOp_apply] at hd
  exact hd

/-- Repaired `(1, 2)` perturbative coefficient
`\rho_{12}(t) = \frac{i}{2}\left(\mathcal{D}_L[[H, \rho^*(t)]] -`
`[H, \mathcal{D}_L[\rho^*(t)]]\right)`. -/
def rhoPerturb12 (H L ρ₀ : Matrix d d ℂ) (t : ℝ) : Matrix d d ℂ :=
  (Complex.I / 2) •
    (dissipatorTerm L (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) -
      (H * dissipatorTerm L (rhoTarget H ρ₀ t) - dissipatorTerm L (rhoTarget H ρ₀ t) * H))

/-- Definitional expansion of `rhoPerturb12`. -/
theorem rhoPerturb12_def (H L ρ₀ : Matrix d d ℂ) (t : ℝ) :
    rhoPerturb12 H L ρ₀ t =
      (Complex.I / 2) •
        (dissipatorTerm L (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) -
          (H * dissipatorTerm L (rhoTarget H ρ₀ t) -
            dissipatorTerm L (rhoTarget H ρ₀ t) * H)) := by rfl

/-- Initial value of `rhoPerturb12` at `t = 0`. -/
@[simp]
theorem rhoPerturb12_zero (H L ρ₀ : Matrix d d ℂ) :
    rhoPerturb12 H L ρ₀ 0 =
      (Complex.I / 2) •
        (dissipatorTerm L (H * ρ₀ - ρ₀ * H) -
          (H * dissipatorTerm L ρ₀ - dissipatorTerm L ρ₀ * H)) := by
  simp [rhoPerturb12_def]

/-- Closed-form time derivative `\dot{\rho}_{12}(t)` for Hermitian `H`. -/
def rhoPerturb12Deriv (H L ρ₀ : Matrix d d ℂ) (t : ℝ) : Matrix d d ℂ :=
  (1 / 2 : ℂ) •
    (dissipatorTerm L
        (H * (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) -
          (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) * H) -
      (H * dissipatorTerm L (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) -
        dissipatorTerm L (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) * H))

/-- Definitional expansion of `rhoPerturb12Deriv`. -/
theorem rhoPerturb12Deriv_def (H L ρ₀ : Matrix d d ℂ) (t : ℝ) :
    rhoPerturb12Deriv H L ρ₀ t =
      (1 / 2 : ℂ) •
        (dissipatorTerm L
            (H * (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) -
              (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) * H) -
          (H * dissipatorTerm L (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) -
            dissipatorTerm L (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) * H)) := by rfl

private def perturb12Op (H L : Matrix d d ℂ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
  (Complex.I / 2) • ((dissipatorOp L).comp (commOp H) - (commOp H).comp (dissipatorOp L))

private lemma perturb12Op_rhoTarget (H L ρ₀ : Matrix d d ℂ) (t : ℝ) :
    perturb12Op H L (rhoTarget H ρ₀ t) = rhoPerturb12 H L ρ₀ t := by
  simp [perturb12Op, commOp_apply, rhoPerturb12_def]

private def perturb12DerivOp (H L : Matrix d d ℂ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
  (1 / 2 : ℂ) •
    ((dissipatorOp L).comp ((commOp H).comp (commOp H)) -
      (commOp H).comp ((dissipatorOp L).comp (commOp H)))

private lemma perturb12DerivOp_rhoTarget (H L ρ₀ : Matrix d d ℂ) (t : ℝ) :
    perturb12DerivOp H L (rhoTarget H ρ₀ t) = rhoPerturb12Deriv H L ρ₀ t := by
  simp [perturb12DerivOp, commOp_apply, rhoPerturb12Deriv_def]

/-- Exact time derivative `HasDerivAt (rhoPerturb12 H L ρ₀) (rhoPerturb12Deriv H L ρ₀ t) t`
for Hermitian `H`. -/
theorem hasDerivAt_rhoPerturb12 {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (L ρ₀ : Matrix d d ℂ) (t : ℝ) :
    HasDerivAt (rhoPerturb12 H L ρ₀) (rhoPerturb12Deriv H L ρ₀ t) t := by
  have hd := hasDerivAt_linearMap_rhoTarget hH (perturb12Op H L) ρ₀ t
  have heq : (fun s : ℝ ↦ perturb12Op H L (rhoTarget H ρ₀ s)) = rhoPerturb12 H L ρ₀ :=
    funext (perturb12Op_rhoTarget H L ρ₀)
  have hval : perturb12Op H L (hamiltonianMap H (rhoTarget H ρ₀ t)) =
      rhoPerturb12Deriv H L ρ₀ t := by
    rw [hamiltonianMap_eq_neg_I_smul_commOp]
    simp only [LinearMap.smul_apply, map_smul]
    rw [← perturb12DerivOp_rhoTarget]
    simp only [perturb12Op, perturb12DerivOp, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, smul_smul]
    have hcoeff : (-Complex.I) * (Complex.I / 2) = (1 / 2 : ℂ) := by
      rw [neg_mul, mul_div_assoc', Complex.I_mul_I]
      norm_num
    rw [hcoeff]
  rwa [heq, hval] at hd

/-- `deriv (rhoPerturb12 H L ρ₀) t = rhoPerturb12Deriv H L ρ₀ t` when `H` is Hermitian. -/
theorem deriv_rhoPerturb12 {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (L ρ₀ : Matrix d d ℂ) (t : ℝ) :
    deriv (rhoPerturb12 H L ρ₀) t = rhoPerturb12Deriv H L ρ₀ t :=
  (hasDerivAt_rhoPerturb12 hH L ρ₀ t).deriv

/-- Repaired `(2, 2)` perturbative coefficient
`\rho_{22}(t) = \frac{1}{2}\mathcal{D}_L[\mathcal{D}_L[\rho^*(t)]]`. -/
def rhoPerturb22 (H L ρ₀ : Matrix d d ℂ) (t : ℝ) : Matrix d d ℂ :=
  (1 / 2 : ℂ) • dissipatorTerm L (dissipatorTerm L (rhoTarget H ρ₀ t))

/-- Definitional expansion of `rhoPerturb22`. -/
theorem rhoPerturb22_def (H L ρ₀ : Matrix d d ℂ) (t : ℝ) :
    rhoPerturb22 H L ρ₀ t =
      (1 / 2 : ℂ) • dissipatorTerm L (dissipatorTerm L (rhoTarget H ρ₀ t)) := by rfl

/-- Initial value of `rhoPerturb22` at `t = 0`. -/
@[simp]
theorem rhoPerturb22_zero (H L ρ₀ : Matrix d d ℂ) :
    rhoPerturb22 H L ρ₀ 0 = (1 / 2 : ℂ) • dissipatorTerm L (dissipatorTerm L ρ₀) := by
  simp [rhoPerturb22_def]

private def perturb22Op (L : Matrix d d ℂ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
  (1 / 2 : ℂ) • (dissipatorOp L).comp (dissipatorOp L)

private lemma perturb22Op_rhoTarget (H L ρ₀ : Matrix d d ℂ) (t : ℝ) :
    perturb22Op L (rhoTarget H ρ₀ t) = rhoPerturb22 H L ρ₀ t := by
  simp [perturb22Op, rhoPerturb22_def]

/-- Time derivative of `rhoPerturb22` for Hermitian `H`. -/
theorem hasDerivAt_rhoPerturb22 {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (L ρ₀ : Matrix d d ℂ) (t : ℝ) :
    HasDerivAt (rhoPerturb22 H L ρ₀)
      ((1 / 2 : ℂ) • dissipatorTerm L (dissipatorTerm L (hamiltonianMap H (rhoTarget H ρ₀ t))))
      t := by
  have hd := hasDerivAt_linearMap_rhoTarget hH (perturb22Op L) ρ₀ t
  have heq : (fun s : ℝ ↦ perturb22Op L (rhoTarget H ρ₀ s)) = rhoPerturb22 H L ρ₀ :=
    funext (perturb22Op_rhoTarget H L ρ₀)
  have hval : perturb22Op L (hamiltonianMap H (rhoTarget H ρ₀ t)) =
      (1 / 2 : ℂ) •
        dissipatorTerm L (dissipatorTerm L (hamiltonianMap H (rhoTarget H ρ₀ t))) := by
    simp [perturb22Op]
  rw [heq, hval] at hd
  exact hd

/-- For `H = 0`, `rhoPerturb22 0 L ρ₀ t` equals `rhoDiagTerm L ρ₀ 2`. -/
theorem rhoPerturb22_zero_ham (L ρ₀ : Matrix d d ℂ) (t : ℝ) :
    rhoPerturb22 (0 : Matrix d d ℂ) L ρ₀ t = rhoDiagTerm L ρ₀ 2 := by
  have hU : unitaryEvol (0 : Matrix d d ℂ) t = 1 := by simp [unitaryEvol_def]
  rw [rhoPerturb22_def, rhoTarget_def, hU, Matrix.unitaryChannel_apply, Matrix.one_mul,
    Matrix.conjTranspose_one, Matrix.mul_one, rhoDiagTerm_def, pow_two, mul_apply_eq_comp,
    dissipatorOp_apply, dissipatorOp_apply]
  norm_num

/-- Third-order `(1, 3)` perturbative coefficient
`\rho_{13}(t) = -\frac{i}{3}[H, \rho_{12}(t)] - \frac{1}{3}\dot{\rho}_{12}(t)`. -/
def rhoPerturb13 (H L ρ₀ : Matrix d d ℂ) (t : ℝ) : Matrix d d ℂ :=
  (-Complex.I / 3) • (H * rhoPerturb12 H L ρ₀ t - rhoPerturb12 H L ρ₀ t * H) -
    (1 / 3 : ℂ) • deriv (rhoPerturb12 H L ρ₀) t

/-- Definitional expansion of `rhoPerturb13`. -/
theorem rhoPerturb13_def (H L ρ₀ : Matrix d d ℂ) (t : ℝ) :
    rhoPerturb13 H L ρ₀ t =
      (-Complex.I / 3) • (H * rhoPerturb12 H L ρ₀ t - rhoPerturb12 H L ρ₀ t * H) -
        (1 / 3 : ℂ) • deriv (rhoPerturb12 H L ρ₀) t := by rfl

/-- Closed-form time derivative `\dot{\rho}_{13}(t)` for Hermitian `H`. -/
def rhoPerturb13Deriv (H L ρ₀ : Matrix d d ℂ) (t : ℝ) : Matrix d d ℂ :=
  (-Complex.I / 3) •
      (H * rhoPerturb12Deriv H L ρ₀ t - rhoPerturb12Deriv H L ρ₀ t * H) -
    (1 / 3 : ℂ) • ((-Complex.I / 2) •
      (dissipatorTerm L
          (H * (H * (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) -
            (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) * H) -
          (H * (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) -
            (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) * H) * H) -
        (H * dissipatorTerm L
            (H * (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) -
              (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) * H) -
          dissipatorTerm L
            (H * (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) -
              (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) * H) * H)))

/-- Definitional expansion of `rhoPerturb13Deriv`. -/
theorem rhoPerturb13Deriv_def (H L ρ₀ : Matrix d d ℂ) (t : ℝ) :
    rhoPerturb13Deriv H L ρ₀ t =
      (-Complex.I / 3) •
          (H * rhoPerturb12Deriv H L ρ₀ t - rhoPerturb12Deriv H L ρ₀ t * H) -
        (1 / 3 : ℂ) • ((-Complex.I / 2) •
          (dissipatorTerm L
              (H * (H * (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) -
                (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) * H) -
              (H * (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) -
                (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) * H) * H) -
            (H * dissipatorTerm L
                (H * (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) -
                  (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) * H) -
              dissipatorTerm L
                (H * (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) -
                  (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) * H) * H))) := by rfl

private def perturb13Op (H L : Matrix d d ℂ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
  (-Complex.I / 3) • (commOp H).comp (perturb12Op H L) - (1 / 3 : ℂ) • perturb12DerivOp H L

private lemma perturb13Op_rhoTarget {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (L ρ₀ : Matrix d d ℂ) (t : ℝ) :
    perturb13Op H L (rhoTarget H ρ₀ t) = rhoPerturb13 H L ρ₀ t := by
  simp only [perturb13Op, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    perturb12Op_rhoTarget, perturb12DerivOp_rhoTarget, commOp_apply, rhoPerturb13_def,
    deriv_rhoPerturb12 hH]

private lemma perturb13Op_hamiltonianMap (H L ρ₀ : Matrix d d ℂ) (t : ℝ) :
    perturb13Op H L (hamiltonianMap H (rhoTarget H ρ₀ t)) = rhoPerturb13Deriv H L ρ₀ t := by
  have h12 : perturb12Op H L (hamiltonianMap H (rhoTarget H ρ₀ t)) =
      rhoPerturb12Deriv H L ρ₀ t := by
    rw [hamiltonianMap_eq_neg_I_smul_commOp]
    simp only [LinearMap.smul_apply, map_smul]
    rw [← perturb12DerivOp_rhoTarget]
    simp only [perturb12Op, perturb12DerivOp, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, smul_smul]
    have hcoeff : (-Complex.I) * (Complex.I / 2) = (1 / 2 : ℂ) := by
      rw [neg_mul, mul_div_assoc', Complex.I_mul_I]
      norm_num
    rw [hcoeff]
  simp only [perturb13Op, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, h12,
    commOp_apply]
  rw [hamiltonianMap_eq_neg_I_smul_commOp]
  simp only [LinearMap.smul_apply, map_smul, perturb12DerivOp, LinearMap.sub_apply,
    LinearMap.comp_apply, commOp_apply, smul_smul]
  have hhalf : (-Complex.I) * (1 / 2 : ℂ) = -Complex.I / 2 := by ring
  rw [hhalf, rhoPerturb13Deriv_def]
  simp only [dissipatorOp_apply, smul_smul]

/-- Smoothness and time derivative of `rhoPerturb13` for Hermitian `H`. -/
theorem hasDerivAt_rhoPerturb13 {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (L ρ₀ : Matrix d d ℂ) (t : ℝ) :
    HasDerivAt (rhoPerturb13 H L ρ₀) (rhoPerturb13Deriv H L ρ₀ t) t := by
  have hd := hasDerivAt_linearMap_rhoTarget hH (perturb13Op H L) ρ₀ t
  have heq : (fun s : ℝ ↦ perturb13Op H L (rhoTarget H ρ₀ s)) = rhoPerturb13 H L ρ₀ :=
    funext (perturb13Op_rhoTarget hH L ρ₀)
  rw [heq, perturb13Op_hamiltonianMap] at hd
  exact hd

/-- Bivariate ODE recurrence at `(l = 1, k = 2)`:
`2 \rho_{12}(t) = -i[H, \rho_{11}(t)] - \dot{\rho}_{11}(t)`. -/
theorem two_smul_rhoPerturb12_eq {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (L ρ₀ : Matrix d d ℂ) (t : ℝ) :
    2 • rhoPerturb12 H L ρ₀ t =
      hamiltonianMap H (rhoPerturb11 H L ρ₀ t) - deriv (rhoPerturb11 H L ρ₀) t := by
  rw [(hasDerivAt_rhoPerturb11 hH L ρ₀ t).deriv, rhoPerturb11_def, rhoPerturb12_def,
    ← Nat.cast_smul_eq_nsmul ℂ 2, smul_smul]
  have h2 : (2 : ℂ) * (Complex.I / 2) = Complex.I := by ring
  push_cast
  rw [h2, hamiltonianMap_apply, hamiltonianMap_apply]
  have hlin : dissipatorTerm L (-Complex.I • (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H)) =
      -Complex.I • dissipatorTerm L (H * rhoTarget H ρ₀ t - rhoTarget H ρ₀ t * H) := by
    rw [← dissipatorOp_apply L, map_smul, dissipatorOp_apply]
  rw [hlin]
  module

/-- Bivariate ODE recurrence at `(l = 2, k = 2)` (using `\rho_{21} = 0`):
`2 \rho_{22}(t) = -i[H, 0] - \dot{0} + \mathcal{D}_L[\rho_{11}(t)]`. -/
theorem two_smul_rhoPerturb22_eq (H L ρ₀ : Matrix d d ℂ) (t : ℝ) :
    2 • rhoPerturb22 H L ρ₀ t =
      hamiltonianMap H 0 - deriv (fun _ : ℝ ↦ (0 : Matrix d d ℂ)) t +
        dissipatorTerm L (rhoPerturb11 H L ρ₀ t) := by
  rw [rhoPerturb22_def, rhoPerturb11_def, ← Nat.cast_smul_eq_nsmul ℂ 2, smul_smul,
    map_zero, deriv_const, sub_zero, zero_add]
  norm_num

/-- Bivariate ODE recurrence at `(l = 1, k = 3)`:
`3 \rho_{13}(t) = -i[H, \rho_{12}(t)] - \dot{\rho}_{12}(t)`. -/
theorem three_smul_rhoPerturb13_eq (H L ρ₀ : Matrix d d ℂ) (t : ℝ) :
    3 • rhoPerturb13 H L ρ₀ t =
      hamiltonianMap H (rhoPerturb12 H L ρ₀ t) - deriv (rhoPerturb12 H L ρ₀) t := by
  rw [rhoPerturb13_def, ← Nat.cast_smul_eq_nsmul ℂ 3, smul_sub, smul_smul, smul_smul,
    hamiltonianMap_apply]
  have h3a : (3 : ℂ) * (-Complex.I / 3) = -Complex.I := by ring
  have h3b : (3 : ℂ) * (1 / 3 : ℂ) = 1 := by ring
  push_cast
  rw [h3a, h3b, one_smul]

/-- Truncated bivariate perturbative ansatz up to total order `l + k ≤ 4`:
`\rho^*(t) + \gamma t \rho_{11}(t) + \gamma t^2 \rho_{12}(t) +`
`\gamma t^3 \rho_{13}(t) + (\gamma t)^2 \rho_{22}(t)`. -/
def rhoApprox (H L ρ₀ : Matrix d d ℂ) (γ t : ℝ) : Matrix d d ℂ :=
  rhoTarget H ρ₀ t + (γ * t : ℂ) • rhoPerturb11 H L ρ₀ t +
    (γ * t ^ 2 : ℂ) • rhoPerturb12 H L ρ₀ t + (γ * t ^ 3 : ℂ) • rhoPerturb13 H L ρ₀ t +
    ((γ * t) ^ 2 : ℂ) • rhoPerturb22 H L ρ₀ t

/-- Definitional expansion of `rhoApprox`. -/
theorem rhoApprox_def (H L ρ₀ : Matrix d d ℂ) (γ t : ℝ) :
    rhoApprox H L ρ₀ γ t =
      rhoTarget H ρ₀ t + (γ * t : ℂ) • rhoPerturb11 H L ρ₀ t +
        (γ * t ^ 2 : ℂ) • rhoPerturb12 H L ρ₀ t +
        (γ * t ^ 3 : ℂ) • rhoPerturb13 H L ρ₀ t +
        ((γ * t) ^ 2 : ℂ) • rhoPerturb22 H L ρ₀ t := by rfl

/-- At `t = 0`, `rhoApprox H L ρ₀ γ 0 = ρ₀`. -/
@[simp]
theorem rhoApprox_zero_time (H L ρ₀ : Matrix d d ℂ) (γ : ℝ) :
    rhoApprox H L ρ₀ γ 0 = ρ₀ := by
  simp [rhoApprox_def]

/-- At `\gamma = 0`, `rhoApprox H L ρ₀ 0 t = rhoTarget H ρ₀ t`. -/
@[simp]
theorem rhoApprox_zero_noise (H L ρ₀ : Matrix d d ℂ) (t : ℝ) :
    rhoApprox H L ρ₀ 0 t = rhoTarget H ρ₀ t := by
  simp [rhoApprox_def]

private lemma hasDerivAt_ofReal_const_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (c : ℂ) * (s : ℂ)) (c : ℂ) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul] using hcomp

private lemma hasDerivAt_ofReal_const_mul_sq (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (c : ℂ) * (s : ℂ) ^ 2) ((2 * c * t : ℝ) : ℂ) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ c * s ^ 2) (2 * c * t) t := by
    have hp := (hasDerivAt_pow 2 t).const_mul c
    refine hp.congr_deriv ?_
    ring
  have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul,
    Complex.ofReal_pow] using hcomp

private lemma hasDerivAt_ofReal_const_mul_cube (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (c : ℂ) * (s : ℂ) ^ 3) ((3 * c * t ^ 2 : ℝ) : ℂ) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ c * s ^ 3) (3 * c * t ^ 2) t := by
    have hp := (hasDerivAt_pow 3 t).const_mul c
    refine hp.congr_deriv ?_
    ring
  have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul,
    Complex.ofReal_pow] using hcomp

private lemma hasDerivAt_ofReal_mul_sq (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((c : ℂ) * (s : ℂ)) ^ 2) ((2 * c ^ 2 * t : ℝ) : ℂ) t := by
  have heq : (fun s : ℝ ↦ ((c : ℂ) * (s : ℂ)) ^ 2) =
      fun s : ℝ ↦ (c ^ 2 : ℂ) * (s : ℂ) ^ 2 := by
    funext s
    rw [mul_pow]
  rw [heq]
  have hd := hasDerivAt_ofReal_const_mul_sq (c ^ 2) t
  simpa only [Complex.ofReal_pow] using hd

/-- Exact Lindblad ODE residual for `rhoApprox`: every `\gamma^l t^k` term with `l + k ≤ 4`
cancels identically, leaving only terms of order `(1, 3)` (integrating to `(1, 4)`),
`(2, 2)` (integrating to `(2, 3)`), `(2, 3)`, and `(3, 2)`. -/
theorem hasDerivAt_rhoApprox_sub_lindbladGenerator {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (L ρ₀ : Matrix d d ℂ) (γ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ rhoApprox H L ρ₀ γ s)
      (lindbladGenerator H γ L (rhoApprox H L ρ₀ γ t) +
        ((γ * t ^ 3 : ℂ) •
          (deriv (rhoPerturb13 H L ρ₀) t - hamiltonianMap H (rhoPerturb13 H L ρ₀ t)) +
        (γ ^ 2 * t ^ 2 : ℂ) •
          (deriv (rhoPerturb22 H L ρ₀) t - hamiltonianMap H (rhoPerturb22 H L ρ₀ t) -
            dissipatorTerm L (rhoPerturb12 H L ρ₀ t)) -
        (γ ^ 2 * t ^ 3 : ℂ) • dissipatorTerm L (rhoPerturb13 H L ρ₀ t) -
        (γ ^ 3 * t ^ 2 : ℂ) • dissipatorTerm L (rhoPerturb22 H L ρ₀ t))) t := by
  have h0 := hasDerivAt_rhoTarget hH ρ₀ t
  have h1 := (hasDerivAt_ofReal_const_mul γ t).smul
    ((hasDerivAt_rhoPerturb11 hH L ρ₀ t).differentiableAt.hasDerivAt)
  have h2 := (hasDerivAt_ofReal_const_mul_sq γ t).smul
    ((hasDerivAt_rhoPerturb12 hH L ρ₀ t).differentiableAt.hasDerivAt)
  have h3 := (hasDerivAt_ofReal_const_mul_cube γ t).smul
    ((hasDerivAt_rhoPerturb13 hH L ρ₀ t).differentiableAt.hasDerivAt)
  have h4 := (hasDerivAt_ofReal_mul_sq γ t).smul
    ((hasDerivAt_rhoPerturb22 hH L ρ₀ t).differentiableAt.hasDerivAt)
  have hall := (((h0.add h1).add h2).add h3).add h4
  have heq :
      (rhoTarget H ρ₀ + (fun s : ℝ ↦ (γ : ℂ) * (s : ℂ)) • rhoPerturb11 H L ρ₀ +
        (fun s : ℝ ↦ (γ : ℂ) * (s : ℂ) ^ 2) • rhoPerturb12 H L ρ₀ +
        (fun s : ℝ ↦ (γ : ℂ) * (s : ℂ) ^ 3) • rhoPerturb13 H L ρ₀ +
        (fun s : ℝ ↦ ((γ : ℂ) * (s : ℂ)) ^ 2) • rhoPerturb22 H L ρ₀) =
      fun s : ℝ ↦ rhoApprox H L ρ₀ γ s := by
    funext s
    simp [rhoApprox_def]
  rw [heq] at hall
  refine hall.congr_deriv ?_
  have hrec12 : deriv (rhoPerturb11 H L ρ₀) t =
      hamiltonianMap H (rhoPerturb11 H L ρ₀ t) - 2 • rhoPerturb12 H L ρ₀ t := by
    rw [two_smul_rhoPerturb12_eq hH L ρ₀ t]
    abel
  have hrec13 : deriv (rhoPerturb12 H L ρ₀) t =
      hamiltonianMap H (rhoPerturb12 H L ρ₀ t) - 3 • rhoPerturb13 H L ρ₀ t := by
    rw [three_smul_rhoPerturb13_eq H L ρ₀ t]
    abel
  have hrec22 : dissipatorTerm L (rhoPerturb11 H L ρ₀ t) =
      2 • rhoPerturb22 H L ρ₀ t := by
    have h := two_smul_rhoPerturb22_eq H L ρ₀ t
    rw [map_zero, deriv_const, sub_zero, zero_add] at h
    exact h.symm
  have h11_def : dissipatorTerm L (rhoTarget H ρ₀ t) = rhoPerturb11 H L ρ₀ t :=
    (rhoPerturb11_def H L ρ₀ t).symm
  rw [lindbladGenerator_apply, rhoApprox_def, map_add, map_add, map_add, map_add,
    map_smul, map_smul, map_smul, map_smul]
  simp_rw [← dissipatorOp_apply L]
  simp only [map_add, map_smul]
  simp_rw [dissipatorOp_apply]
  rw [h11_def, hrec12, hrec13, hrec22]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, smul_add, smul_sub,
    smul_smul]
  module

private lemma hasDerivAt_eval_clm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {f : ℝ → (E →L[ℂ] E)} {f' : E →L[ℂ] E} {v : ℝ → E} {v' : E} {t : ℝ}
    (hf : HasDerivAt f f' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s : ℝ ↦ (f s) (v s)) (f' (v t) + (f t) v') t := by
  have hb : IsBoundedBilinearMap ℝ (fun p : (E →L[ℂ] E) × E ↦ p.1 p.2) :=
    { add_left := fun _ _ _ ↦ rfl
      smul_left := fun _ _ _ ↦ rfl
      add_right := fun L _ _ ↦ L.map_add _ _
      smul_right := fun c L x ↦ L.map_smul_of_tower c x
      bound := ⟨1, one_pos, fun L x ↦ by simpa using L.le_opNorm x⟩ }
  have hbd := ((hb.hasFDerivAt (f t, v t)).comp t
    (hf.hasFDerivAt.prodMk hv.hasFDerivAt)).hasDerivAt
  refine hbd.congr_deriv ?_
  simp [IsBoundedBilinearMap.deriv, add_comm]

/-- Quantitative Duhamel remainder bound for `|γ| ≤ 1`, `|t| ≤ 1` when `H` is Hermitian:
`‖expLindbladPropagator H γ L t ρ₀ - rhoApprox H L ρ₀ γ t‖ ≤`
`C * (|γ| * |t| ^ 4 + |γ| ^ 2 * |t| ^ 3 + |γ| ^ 3 * |t| ^ 3)`. -/
theorem expLindbladPropagator_sub_rhoApprox_bound {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (L ρ₀ : Matrix d d ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ t : ℝ, |γ| ≤ 1 → |t| ≤ 1 →
      ‖expLindbladPropagator H γ L t ρ₀ - rhoApprox H L ρ₀ γ t‖ ≤
        C * (|γ| * |t| ^ 4 + |γ| ^ 2 * |t| ^ 3 + |γ| ^ 3 * |t| ^ 3) := by
  let ΦH : Matrix d d ℂ →L[ℂ] Matrix d d ℂ := (hamiltonianMap H).toContinuousLinearMap
  let ΦL : Matrix d d ℂ →L[ℂ] Matrix d d ℂ := (dissipatorOp L).toContinuousLinearMap
  let Ψ₁₃ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
    (perturb13Op H L).comp (hamiltonianMap H) - (hamiltonianMap H).comp (perturb13Op H L)
  let Ψ₂₂ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
    (perturb22Op L).comp (hamiltonianMap H) - (hamiltonianMap H).comp (perturb22Op L) -
      (dissipatorOp L).comp (perturb12Op H L)
  let Ψ'₁₃ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ := (dissipatorOp L).comp (perturb13Op H L)
  let Ψ'₂₂ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ := (dissipatorOp L).comp (perturb22Op L)
  let Bσ : ℝ := Real.exp ‖ΦH‖ * ‖ρ₀‖
  let S : ℝ := ‖Ψ₁₃.toContinuousLinearMap‖ + ‖Ψ₂₂.toContinuousLinearMap‖ +
    ‖Ψ'₁₃.toContinuousLinearMap‖ + ‖Ψ'₂₂.toContinuousLinearMap‖
  let C : ℝ := Real.exp (‖ΦH‖ + ‖ΦL‖) * S * Bσ
  refine ⟨C, by positivity, fun γ t hγ ht ↦ ?_⟩
  let Lclm : Matrix d d ℂ →L[ℂ] Matrix d d ℂ := (lindbladGenerator H γ L).toContinuousLinearMap
  let R : ℝ → Matrix d d ℂ := fun s ↦
    (γ * s ^ 3 : ℂ) • Ψ₁₃ (rhoTarget H ρ₀ s) +
    (γ ^ 2 * s ^ 2 : ℂ) • Ψ₂₂ (rhoTarget H ρ₀ s) -
    (γ ^ 2 * s ^ 3 : ℂ) • Ψ'₁₃ (rhoTarget H ρ₀ s) -
    (γ ^ 3 * s ^ 2 : ℂ) • Ψ'₂₂ (rhoTarget H ρ₀ s)
  have hR_eq : ∀ s : ℝ, R s =
      (γ * s ^ 3 : ℂ) •
        (deriv (rhoPerturb13 H L ρ₀) s - hamiltonianMap H (rhoPerturb13 H L ρ₀ s)) +
      (γ ^ 2 * s ^ 2 : ℂ) •
        (deriv (rhoPerturb22 H L ρ₀) s - hamiltonianMap H (rhoPerturb22 H L ρ₀ s) -
          dissipatorTerm L (rhoPerturb12 H L ρ₀ s)) -
      (γ ^ 2 * s ^ 3 : ℂ) • dissipatorTerm L (rhoPerturb13 H L ρ₀ s) -
      (γ ^ 3 * s ^ 2 : ℂ) • dissipatorTerm L (rhoPerturb22 H L ρ₀ s) := by
    intro s
    have hd13 : deriv (rhoPerturb13 H L ρ₀) s =
        perturb13Op H L (hamiltonianMap H (rhoTarget H ρ₀ s)) := by
      rw [(hasDerivAt_rhoPerturb13 hH L ρ₀ s).deriv, perturb13Op_hamiltonianMap]
    have hd22 : deriv (rhoPerturb22 H L ρ₀) s =
        perturb22Op L (hamiltonianMap H (rhoTarget H ρ₀ s)) := by
      have hd := (hasDerivAt_rhoPerturb22 hH L ρ₀ s).deriv
      simpa [perturb22Op] using hd
    simp only [R, Ψ₁₃, Ψ₂₂, Ψ'₁₃, Ψ'₂₂, LinearMap.sub_apply, LinearMap.comp_apply,
      dissipatorOp_apply, perturb12Op_rhoTarget, perturb13Op_rhoTarget hH, perturb22Op_rhoTarget,
      hd13, hd22]
  have hF_deriv : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • Lclm) (rhoApprox H L ρ₀ γ u))
        (NormedSpace.exp ((t - s) • Lclm) (R s)) s := by
    intro s
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • Lclm))
        (-(NormedSpace.exp ((t - s) • Lclm) * Lclm)) s :=
      (hasDerivAt_exp_smul_const Lclm (t - s)).comp_const_sub t s
    have hrho := hasDerivAt_rhoApprox_sub_lindbladGenerator hH L ρ₀ γ s
    rw [← hR_eq s] at hrho
    have hev := hasDerivAt_eval_clm hexp hrho
    refine hev.congr_deriv ?_
    change (-(NormedSpace.exp ((t - s) • Lclm) * Lclm)) (rhoApprox H L ρ₀ γ s) +
        NormedSpace.exp ((t - s) • Lclm) (Lclm (rhoApprox H L ρ₀ γ s) + R s) =
      NormedSpace.exp ((t - s) • Lclm) (R s)
    simp only [neg_apply, mul_apply_eq_comp, map_add]
    abel
  have hσ_cont : Continuous (rhoTarget H ρ₀) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_rhoTarget hH ρ₀ s).continuousAt
  have hR_cont : Continuous R := by
    have hΨ₁₃ : Continuous fun s : ℝ ↦ Ψ₁₃.toContinuousLinearMap (rhoTarget H ρ₀ s) :=
      Ψ₁₃.toContinuousLinearMap.continuous.comp hσ_cont
    have hΨ₂₂ : Continuous fun s : ℝ ↦ Ψ₂₂.toContinuousLinearMap (rhoTarget H ρ₀ s) :=
      Ψ₂₂.toContinuousLinearMap.continuous.comp hσ_cont
    have hΨ'₁₃ : Continuous fun s : ℝ ↦ Ψ'₁₃.toContinuousLinearMap (rhoTarget H ρ₀ s) :=
      Ψ'₁₃.toContinuousLinearMap.continuous.comp hσ_cont
    have hΨ'₂₂ : Continuous fun s : ℝ ↦ Ψ'₂₂.toContinuousLinearMap (rhoTarget H ρ₀ s) :=
      Ψ'₂₂.toContinuousLinearMap.continuous.comp hσ_cont
    have hsm1 : Continuous fun s : ℝ ↦ (γ * s ^ 3 : ℂ) := by fun_prop
    have hsm2 : Continuous fun s : ℝ ↦ (γ ^ 2 * s ^ 2 : ℂ) := by fun_prop
    have hsm3 : Continuous fun s : ℝ ↦ (γ ^ 2 * s ^ 3 : ℂ) := by fun_prop
    have hsm4 : Continuous fun s : ℝ ↦ (γ ^ 3 * s ^ 2 : ℂ) := by fun_prop
    exact (((hsm1.smul hΨ₁₃).add (hsm2.smul hΨ₂₂)).sub (hsm3.smul hΨ'₁₃)).sub
      (hsm4.smul hΨ'₂₂)
  have hint_cont : Continuous fun s : ℝ ↦ NormedSpace.exp ((t - s) • Lclm) (R s) :=
    ((differentiable_exp_smul_const ℝ Lclm).continuous.comp
      (continuous_const.sub continuous_id)).clm_apply hR_cont
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
    (hint_cont.intervalIntegrable 0 t)
  have h0_val : NormedSpace.exp ((t - 0) • Lclm) (rhoApprox H L ρ₀ γ 0) =
      expLindbladPropagator H γ L t ρ₀ := by
    have hsm : (t • lindbladGenerator H γ L).toContinuousLinearMap = t • Lclm := by
      ext1 x; simp [Lclm]
    rw [sub_zero, rhoApprox_zero_time, expLindbladPropagator_def, expLinearMap_def, hsm]
    rfl
  have ht_val : NormedSpace.exp ((t - t) • Lclm) (rhoApprox H L ρ₀ γ t) =
      rhoApprox H L ρ₀ γ t := by
    simp
  rw [h0_val, ht_val] at hFTC
  have hdiff_eq : expLindbladPropagator H γ L t ρ₀ - rhoApprox H L ρ₀ γ t =
      -(∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • Lclm) (R s)) := by
    rw [hFTC, neg_sub]
  have hLclm_le : ‖Lclm‖ ≤ ‖ΦH‖ + ‖ΦL‖ := by
    have hsplit : Lclm = ΦH + (γ : ℂ) • ΦL := by
      ext1 X
      simp [Lclm, ΦH, ΦL, lindbladGenerator_apply]
    calc
      ‖Lclm‖ ≤ ‖ΦH‖ + ‖(γ : ℂ) • ΦL‖ := by rw [hsplit]; exact norm_add_le _ _
      _ = ‖ΦH‖ + |γ| * ‖ΦL‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖ΦH‖ + 1 * ‖ΦL‖ := by gcongr
      _ = ‖ΦH‖ + ‖ΦL‖ := by ring
  have hσ_le : ∀ s : ℝ, |s| ≤ 1 → ‖rhoTarget H ρ₀ s‖ ≤ Bσ := by
    intro s hs
    have h1 : rhoTarget H ρ₀ s = (NormedSpace.exp (s • ΦH)) ρ₀ := by
      have hsm : (s • hamiltonianMap H).toContinuousLinearMap = s • ΦH := by
        ext1 X; simp [ΦH]
      rw [rhoTarget_def, ← expLinearMap_hamiltonianMap_eq_unitaryChannel hH s, expLinearMap_def,
        hsm]
      rfl
    calc
      ‖rhoTarget H ρ₀ s‖
        ≤ ‖NormedSpace.exp (s • ΦH)‖ * ‖ρ₀‖ := by
          rw [h1]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ Real.exp (‖ΦH‖ * ‖s‖) * ‖ρ₀‖ := by
          gcongr; exact TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le ΦH s
      _ ≤ Real.exp ‖ΦH‖ * ‖ρ₀‖ := by
          gcongr
          rw [Real.norm_eq_abs]
          exact mul_le_of_le_one_right (norm_nonneg _) hs
  have hBσ : 0 ≤ Bσ := by dsimp [Bσ]; positivity
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) t,
      ‖NormedSpace.exp ((t - s) • Lclm) (R s)‖ ≤
        C * (|γ| * |t| ^ 3 + |γ| ^ 2 * |t| ^ 2 + |γ| ^ 3 * |t| ^ 2) := by
    intro s hs
    have hs_abs : |s| ≤ |t| := by
      rcases le_or_gt 0 t with ht0 | ht0
      · rw [Set.uIoc_of_le ht0] at hs
        rw [abs_of_pos hs.1, abs_of_nonneg ht0]
        exact hs.2
      · rw [Set.uIoc_of_ge ht0.le] at hs
        rw [abs_of_nonpos hs.2, abs_of_neg ht0]
        linarith [hs.1]
    have hts_abs : |t - s| ≤ |t| := by
      rcases le_or_gt 0 t with ht0 | ht0
      · rw [Set.uIoc_of_le ht0] at hs
        rw [abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg ht0]
        linarith [hs.1]
      · rw [Set.uIoc_of_ge ht0.le] at hs
        rw [abs_of_nonpos (sub_nonpos.mpr hs.1.le), abs_of_neg ht0]
        linarith [hs.2]
    have hs1 : |s| ≤ 1 := hs_abs.trans ht
    have hts1 : |t - s| ≤ 1 := hts_abs.trans ht
    have hexp_le : ‖NormedSpace.exp ((t - s) • Lclm)‖ ≤ Real.exp (‖ΦH‖ + ‖ΦL‖) := by
      calc
        ‖NormedSpace.exp ((t - s) • Lclm)‖
          ≤ Real.exp (‖Lclm‖ * ‖t - s‖) :=
            TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le Lclm (t - s)
        _ ≤ Real.exp ((‖ΦH‖ + ‖ΦL‖) * 1) := by
            refine Real.exp_le_exp.mpr ?_
            rw [Real.norm_eq_abs]
            exact mul_le_mul hLclm_le hts1 (abs_nonneg _) (by positivity)
        _ = Real.exp (‖ΦH‖ + ‖ΦL‖) := by rw [mul_one]
    have hσs : ‖rhoTarget H ρ₀ s‖ ≤ Bσ := hσ_le s hs1
    have hΨ13 : ‖(γ * s ^ 3 : ℂ) • Ψ₁₃ (rhoTarget H ρ₀ s)‖ ≤
        (‖Ψ₁₃.toContinuousLinearMap‖ * Bσ) * (|γ| * |t| ^ 3) := by
      simp only [norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc
        |γ| * |s| ^ 3 * ‖Ψ₁₃ (rhoTarget H ρ₀ s)‖
          ≤ |γ| * |t| ^ 3 * (‖Ψ₁₃.toContinuousLinearMap‖ * ‖rhoTarget H ρ₀ s‖) := by
            gcongr
            exact Ψ₁₃.toContinuousLinearMap.le_opNorm _
        _ ≤ |γ| * |t| ^ 3 * (‖Ψ₁₃.toContinuousLinearMap‖ * Bσ) := by gcongr
        _ = (‖Ψ₁₃.toContinuousLinearMap‖ * Bσ) * (|γ| * |t| ^ 3) := by ring
    have hΨ22 : ‖(γ ^ 2 * s ^ 2 : ℂ) • Ψ₂₂ (rhoTarget H ρ₀ s)‖ ≤
        (‖Ψ₂₂.toContinuousLinearMap‖ * Bσ) * (|γ| ^ 2 * |t| ^ 2) := by
      simp only [norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc
        |γ| ^ 2 * |s| ^ 2 * ‖Ψ₂₂ (rhoTarget H ρ₀ s)‖
          ≤ |γ| ^ 2 * |t| ^ 2 * (‖Ψ₂₂.toContinuousLinearMap‖ * ‖rhoTarget H ρ₀ s‖) := by
            gcongr
            exact Ψ₂₂.toContinuousLinearMap.le_opNorm _
        _ ≤ |γ| ^ 2 * |t| ^ 2 * (‖Ψ₂₂.toContinuousLinearMap‖ * Bσ) := by gcongr
        _ = (‖Ψ₂₂.toContinuousLinearMap‖ * Bσ) * (|γ| ^ 2 * |t| ^ 2) := by ring
    have hΨ'13 : ‖(γ ^ 2 * s ^ 3 : ℂ) • Ψ'₁₃ (rhoTarget H ρ₀ s)‖ ≤
        (‖Ψ'₁₃.toContinuousLinearMap‖ * Bσ) * (|γ| ^ 2 * |t| ^ 2) := by
      simp only [norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hs3_le_2 : |s| ^ 3 ≤ |t| ^ 2 := by
        calc
          |s| ^ 3 = |s| ^ 2 * |s| := by ring
          _ ≤ |t| ^ 2 * 1 := by gcongr
          _ = |t| ^ 2 := mul_one _
      calc
        |γ| ^ 2 * |s| ^ 3 * ‖Ψ'₁₃ (rhoTarget H ρ₀ s)‖
          ≤ |γ| ^ 2 * |t| ^ 2 * (‖Ψ'₁₃.toContinuousLinearMap‖ * ‖rhoTarget H ρ₀ s‖) := by
            gcongr
            exact Ψ'₁₃.toContinuousLinearMap.le_opNorm _
        _ ≤ |γ| ^ 2 * |t| ^ 2 * (‖Ψ'₁₃.toContinuousLinearMap‖ * Bσ) := by gcongr
        _ = (‖Ψ'₁₃.toContinuousLinearMap‖ * Bσ) * (|γ| ^ 2 * |t| ^ 2) := by ring
    have hΨ'22 : ‖(γ ^ 3 * s ^ 2 : ℂ) • Ψ'₂₂ (rhoTarget H ρ₀ s)‖ ≤
        (‖Ψ'₂₂.toContinuousLinearMap‖ * Bσ) * (|γ| ^ 3 * |t| ^ 2) := by
      simp only [norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc
        |γ| ^ 3 * |s| ^ 2 * ‖Ψ'₂₂ (rhoTarget H ρ₀ s)‖
          ≤ |γ| ^ 3 * |t| ^ 2 * (‖Ψ'₂₂.toContinuousLinearMap‖ * ‖rhoTarget H ρ₀ s‖) := by
            gcongr
            exact Ψ'₂₂.toContinuousLinearMap.le_opNorm _
        _ ≤ |γ| ^ 3 * |t| ^ 2 * (‖Ψ'₂₂.toContinuousLinearMap‖ * Bσ) := by gcongr
        _ = (‖Ψ'₂₂.toContinuousLinearMap‖ * Bσ) * (|γ| ^ 3 * |t| ^ 2) := by ring
    have hR_le : ‖R s‖ ≤ S * Bσ * (|γ| * |t| ^ 3 + |γ| ^ 2 * |t| ^ 2 + |γ| ^ 3 * |t| ^ 2) := by
      have htri : ‖R s‖ ≤
          ‖(γ * s ^ 3 : ℂ) • Ψ₁₃ (rhoTarget H ρ₀ s)‖ +
          ‖(γ ^ 2 * s ^ 2 : ℂ) • Ψ₂₂ (rhoTarget H ρ₀ s)‖ +
          ‖(γ ^ 2 * s ^ 3 : ℂ) • Ψ'₁₃ (rhoTarget H ρ₀ s)‖ +
          ‖(γ ^ 3 * s ^ 2 : ℂ) • Ψ'₂₂ (rhoTarget H ρ₀ s)‖ := by
        dsimp only [R]
        exact (norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      have hS1 : ‖Ψ₁₃.toContinuousLinearMap‖ ≤ S := by
        dsimp [S]
        linarith [norm_nonneg Ψ₂₂.toContinuousLinearMap,
          norm_nonneg Ψ'₁₃.toContinuousLinearMap, norm_nonneg Ψ'₂₂.toContinuousLinearMap]
      have hS23 : ‖Ψ₂₂.toContinuousLinearMap‖ + ‖Ψ'₁₃.toContinuousLinearMap‖ ≤ S := by
        dsimp [S]
        linarith [norm_nonneg Ψ₁₃.toContinuousLinearMap, norm_nonneg Ψ'₂₂.toContinuousLinearMap]
      have hS4 : ‖Ψ'₂₂.toContinuousLinearMap‖ ≤ S := by
        dsimp [S]
        linarith [norm_nonneg Ψ₁₃.toContinuousLinearMap,
          norm_nonneg Ψ₂₂.toContinuousLinearMap, norm_nonneg Ψ'₁₃.toContinuousLinearMap]
      have h1 : ‖Ψ₁₃.toContinuousLinearMap‖ * Bσ * (|γ| * |t| ^ 3) ≤
          S * Bσ * (|γ| * |t| ^ 3) := by gcongr
      have h23 : (‖Ψ₂₂.toContinuousLinearMap‖ + ‖Ψ'₁₃.toContinuousLinearMap‖) * Bσ *
          (|γ| ^ 2 * |t| ^ 2) ≤ S * Bσ * (|γ| ^ 2 * |t| ^ 2) := by gcongr
      have h4 : ‖Ψ'₂₂.toContinuousLinearMap‖ * Bσ * (|γ| ^ 3 * |t| ^ 2) ≤
          S * Bσ * (|γ| ^ 3 * |t| ^ 2) := by gcongr
      have hsum :
          ‖Ψ₁₃.toContinuousLinearMap‖ * Bσ * (|γ| * |t| ^ 3) +
            ‖Ψ₂₂.toContinuousLinearMap‖ * Bσ * (|γ| ^ 2 * |t| ^ 2) +
            ‖Ψ'₁₃.toContinuousLinearMap‖ * Bσ * (|γ| ^ 2 * |t| ^ 2) +
            ‖Ψ'₂₂.toContinuousLinearMap‖ * Bσ * (|γ| ^ 3 * |t| ^ 2) ≤
          S * Bσ * (|γ| * |t| ^ 3 + |γ| ^ 2 * |t| ^ 2 + |γ| ^ 3 * |t| ^ 2) := by
        linarith
      exact htri.trans ((add_le_add (add_le_add (add_le_add hΨ13 hΨ22) hΨ'13) hΨ'22).trans hsum)
    calc
      ‖NormedSpace.exp ((t - s) • Lclm) (R s)‖
        ≤ ‖NormedSpace.exp ((t - s) • Lclm)‖ * ‖R s‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ Real.exp (‖ΦH‖ + ‖ΦL‖) *
            (S * Bσ * (|γ| * |t| ^ 3 + |γ| ^ 2 * |t| ^ 2 + |γ| ^ 3 * |t| ^ 2)) :=
          mul_le_mul hexp_le hR_le (norm_nonneg _) (by positivity)
      _ = C * (|γ| * |t| ^ 3 + |γ| ^ 2 * |t| ^ 2 + |γ| ^ 3 * |t| ^ 2) := by
          simp only [C]; ring
  calc
    ‖expLindbladPropagator H γ L t ρ₀ - rhoApprox H L ρ₀ γ t‖
      = ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • Lclm) (R s)‖ := by
        rw [hdiff_eq, norm_neg]
    _ ≤ C * (|γ| * |t| ^ 3 + |γ| ^ 2 * |t| ^ 2 + |γ| ^ 3 * |t| ^ 2) * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = C * (|γ| * |t| ^ 4 + |γ| ^ 2 * |t| ^ 3 + |γ| ^ 3 * |t| ^ 3) := by
        rw [sub_zero]; ring

/-- Order `l + k ≥ 5` corollary of `expLindbladPropagator_sub_rhoApprox_bound`: for `|γ| ≤ 1`,
`|t| ≤ 1`, `‖ρ(t) - rhoApprox γ t‖ ≤ C * (|γ| * |t|^4 + |γ|^2 * |t|^3 + |γ|^3 * |t|^2)`. -/
theorem expLindbladPropagator_sub_rhoApprox_order_five_bound {H : Matrix d d ℂ}
    (hH : H.IsHermitian) (L ρ₀ : Matrix d d ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ t : ℝ, |γ| ≤ 1 → |t| ≤ 1 →
      ‖expLindbladPropagator H γ L t ρ₀ - rhoApprox H L ρ₀ γ t‖ ≤
        C * (|γ| * |t| ^ 4 + |γ| ^ 2 * |t| ^ 3 + |γ| ^ 3 * |t| ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := expLindbladPropagator_sub_rhoApprox_bound hH L ρ₀
  refine ⟨C, hC, fun γ t hγ ht ↦ (hbound γ t hγ ht).trans ?_⟩
  have ht32 : |t| ^ 3 ≤ |t| ^ 2 := by
    calc
      |t| ^ 3 = |t| ^ 2 * |t| := by ring
      _ ≤ |t| ^ 2 * 1 := by gcongr
      _ = |t| ^ 2 := mul_one _
  gcongr

end BivariatePerturbativeExpansion

/-! ### 3. Compiling `Fin 2` errata witnesses and sharp repairs -/

section ErrataWitnesses

/-- Second-order `(2, 2)` counterexample on `Fin 2`: with pure state
`\rho_0 = |0\rangle\langle 0|`, `H = 0`, and `L = X`, `\mathcal{D}[\mathcal{D}[\rho_0]]` differs
from the true coefficient `\rho_{22} = \frac{1}{2}\mathcal{D}[\mathcal{D}[\rho_0]]` (entry
`(0, 0)` is `2 ≠ 1`). -/
theorem erratum_rho22_paper_formula_ne :
    let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
    let L : Matrix (Fin 2) (Fin 2) ℂ := QuantumInformation.pauliXMat.map Complex.ofReal
    IsPureState ρ₀ ∧
      dissipatorTerm L (dissipatorTerm L ρ₀) ≠
        rhoPerturb22 (0 : Matrix (Fin 2) (Fin 2) ℂ) L ρ₀ 0 := by
  intro ρ₀ L
  refine ⟨isPureState_single (0 : Fin 2), fun heq ↦ ?_⟩
  have h00 := congr_fun₂ heq 0 0
  have hDD00 : dissipatorTerm L (dissipatorTerm L ρ₀) 0 0 = 2 := by
    simp only [dissipatorTerm_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, ρ₀, L, Matrix.map_apply]
    norm_num
  rw [rhoPerturb22_zero, Matrix.smul_apply, smul_eq_mul, hDD00] at h00
  norm_num at h00

/-- Second-order `(2, 2)` repair on `Fin 2`: `rhoPerturb22 0 L ρ₀ 0` equals the second diagonal
exponential series coefficient `rhoDiagTerm L ρ₀ 2` (`\frac{1}{2}\mathcal{D}^2[\rho_0]`). -/
theorem erratum_rho22_repair :
    let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
    let L : Matrix (Fin 2) (Fin 2) ℂ := QuantumInformation.pauliXMat.map Complex.ofReal
    rhoPerturb22 (0 : Matrix (Fin 2) (Fin 2) ℂ) L ρ₀ 0 = rhoDiagTerm L ρ₀ 2 := by
  intro ρ₀ L
  exact rhoPerturb22_zero_ham L ρ₀ 0

/-- First-order-in-`\gamma`, second-order-in-`t` counterexample on `Fin 2`: with pure state
`\rho_0 = |0\rangle\langle 0|`, Hermitian Hamiltonian `H = X`, and `L = Z`, the expression
`\frac{i}{2}(\mathcal{D}[[H,\rho_0]] - [H,\rho_0])` differs from the true repaired coefficient
`\rho_{12} = \frac{i}{2}(\mathcal{D}[[H,\rho_0]] - [H,\mathcal{D}[\rho_0]])` (entry `(0, 1)`
is `\frac{3}{2}i ≠ i`). -/
theorem erratum_rho12_paper_formula_ne :
    let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
    let H : Matrix (Fin 2) (Fin 2) ℂ := QuantumInformation.pauliXMat.map Complex.ofReal
    let L : Matrix (Fin 2) (Fin 2) ℂ := QuantumInformation.pauliZMat.map Complex.ofReal
    IsPureState ρ₀ ∧ H.IsHermitian ∧
      (Complex.I / 2) • (dissipatorTerm L (H * ρ₀ - ρ₀ * H) - (H * ρ₀ - ρ₀ * H)) ≠
        rhoPerturb12 H L ρ₀ 0 := by
  intro ρ₀ H L
  have hH_herm : H.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  refine ⟨isPureState_single (0 : Fin 2), hH_herm, fun heq ↦ ?_⟩
  have h01 := congr_fun₂ heq 0 1
  have hDρ0 : dissipatorTerm L ρ₀ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dissipatorTerm_def, ρ₀, L, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hC01 : (H * ρ₀ - ρ₀ * H) 0 1 = -1 := by
    simp [H, ρ₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hDC01 : dissipatorTerm L (H * ρ₀ - ρ₀ * H) 0 1 = 2 := by
    simp only [dissipatorTerm_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, ρ₀, H, L, Matrix.map_apply]
    norm_num
  rw [rhoPerturb12_zero, hDρ0] at h01
  simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, hDC01, hC01] at h01
  have him := congrArg Complex.im h01
  simp only [Complex.mul_im, Complex.div_ofNat_re, Complex.I_re, zero_div, Complex.div_ofNat_im,
    Complex.I_im, zero_mul] at him
  norm_num at him

/-- Repaired `(1, 2)` coefficient `rhoPerturb12` (with `\mathcal{D}` applied to `\rho^*` inside
`[H, \mathcal{D}[\rho^*]]`) solves the `k = 2` ODE recurrence
`2 \rho_{12}(t) = -i[H, \rho_{11}(t)] - \dot{\rho}_{11}(t)`. -/
theorem erratum_rho12_repair :
    let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
    let H : Matrix (Fin 2) (Fin 2) ℂ := QuantumInformation.pauliXMat.map Complex.ofReal
    let L : Matrix (Fin 2) (Fin 2) ℂ := QuantumInformation.pauliZMat.map Complex.ofReal
    ∀ t : ℝ, 2 • rhoPerturb12 H L ρ₀ t =
      hamiltonianMap H (rhoPerturb11 H L ρ₀ t) - deriv (rhoPerturb11 H L ρ₀) t := by
  intro ρ₀ H L t
  have hH_herm : H.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  exact two_smul_rhoPerturb12_eq hH_herm L ρ₀ t

/-- Haar second-moment counterexample on `Fin 2`: with pure state `\rho = |0\rangle\langle 0|`
and non-Hermitian spin raising operator `M = J_+ = E_{01}`, the Haar integral of
`\mathrm{Tr}(U \rho U^\dagger M)^2` vanishes (`= 0`), whereas
`\frac{1}{d(d+1)}(\mathrm{Tr}(M^\dagger M) + \mathrm{Tr}(M)^2)` equals `1/6`. -/
theorem erratum_weingarten_sq_ne :
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
    let M : Matrix (Fin 2) (Fin 2) ℂ := spinJPlus 2
    IsPureState ρ ∧
      (∫ U : Matrix.unitaryGroup (Fin 2) ℂ,
          (((U : Matrix (Fin 2) (Fin 2) ℂ) * ρ * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * M).trace) ^ 2
          ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ)) ≠
        ((2 * (2 + 1) : ℂ)⁻¹ * ((Mᴴ * M).trace + M.trace ^ 2)) := by
  intro ρ M
  refine ⟨isPureState_single (0 : Fin 2), ?_⟩
  have hM_single : M = Matrix.single (0 : Fin 2) 1 (1 : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
    norm_num
  have hMM : M * M = 0 := by
    rw [hM_single]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hMtr : M.trace = 0 := by
    rw [hM_single]
    simp [Matrix.trace]
  have hMH_M : (Mᴴ * M).trace = 1 := by
    rw [hM_single]
    simp [Matrix.trace]
  have hLHS :
      (∫ U : Matrix.unitaryGroup (Fin 2) ℂ,
          (((U : Matrix (Fin 2) (Fin 2) ℂ) * ρ * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * M).trace) ^ 2
          ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ)) = 0 := by
    simp_rw [sq]
    rw [Matrix.integral_unitaryGroup_trace_conj_mul_sq (by simp) ρ M M, hMM, hMtr]
    simp
  rw [hLHS, hMH_M, hMtr]
  norm_num

/-- Haar second-moment repair on `Fin 2`: replacing `\mathrm{Tr}(U \rho U^\dagger M)^2` by the
squared modulus `\|\mathrm{Tr}(U \rho U^\dagger M)\|^2 =`
`\mathrm{Tr}(U \rho U^\dagger M)\mathrm{Tr}(U \rho U^\dagger M^\dagger)` recovers the exact
Haar average `(1 / 6 : ℝ)` on `M = J_+`. -/
theorem erratum_weingarten_normSq_repair :
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
    let M : Matrix (Fin 2) (Fin 2) ℂ := spinJPlus 2
    (∫ U : Matrix.unitaryGroup (Fin 2) ℂ,
        ‖((U : Matrix (Fin 2) (Fin 2) ℂ) * ρ * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * M).trace‖ ^ 2
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ)) =
      (6⁻¹ : ℝ) * (RCLike.re (Mᴴ * M).trace + ‖M.trace‖ ^ 2) ∧
      (6⁻¹ : ℝ) * (RCLike.re (Mᴴ * M).trace + ‖M.trace‖ ^ 2) = 1 / 6 := by
  intro ρ M
  have hρ := isPureState_single (0 : Fin 2)
  have hint := Matrix.integral_unitaryGroup_normSq_trace_conj_mul hρ.isHermitian hρ.trace
    hρ.mul_self M
  have hcard : ((Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ) + 1))⁻¹ =
      (6⁻¹ : ℝ) := by
    norm_num
  rw [hcard] at hint
  have hM_single : M = Matrix.single (0 : Fin 2) 1 (1 : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
    norm_num
  have hMtr : M.trace = 0 := by
    rw [hM_single]
    simp [Matrix.trace]
  have hMH_M : (Mᴴ * M).trace = 1 := by
    rw [hM_single]
    simp [Matrix.trace]
  refine ⟨hint, ?_⟩
  rw [hMH_M, hMtr]
  norm_num

end ErrataWitnesses

end Papers.arxiv_2302_04543
