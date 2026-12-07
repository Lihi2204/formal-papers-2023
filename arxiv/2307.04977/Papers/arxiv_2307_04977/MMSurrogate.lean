module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Xie, Hengtao He, Shenghui Song, Yonina
   C. Eldar, "Model-Driven Sensing-Node Selection and Power Allocation for Tracking Maneuvering
   Targets in Perceptive Mobile Networks", arXiv:2307.04977 (v2),
   https://arxiv.org/abs/2307.04977. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ADMM.Basic
public import PaperLib.Optimization.Nonconvex.MajorizationMinimization.Basic
public import Papers.arxiv_2307_04977.SystemModel

import PaperLib.Analysis.Matrix.CurveDeriv
import PaperLib.Analysis.Matrix.FractionalPower
import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# MM Surrogate and ADMM Sensing-Node Selection (`arXiv:2307.04977v2`, Section III-A)

Formalizes the exponential `l₀` sparsity surrogate, the Majorization-Minimization (MM) quadratic
upper bound for the log-det PCRLB cost, the ADMM splitting updates on the box-simplex constraint,
the diagonal-surrogate specialization, and three verified errata in Section III-A
of Lei Xie, Hengtao He, Shenghui Song, and Yonina C. Eldar, *Model-Driven Sensing-Node Selection
and Power Allocation for Tracking Maneuvering Targets in Perceptive Mobile Networks*,
`arXiv:2307.04977v2`.

All results are proved under standard Lean axioms.

## Main declarations

- `l0Approx`, `tendsto_l0Approx_atTop`, `continuous_l0Approx`, `monotoneOn_l0Approx`,
  `concaveOn_l0Approx`, `gradL0Approx`, `hasFDerivAt_l0Approx`, `l0ApproxSurr`,
  `isMajorizerOn_l0ApproxSurr`: the concave exponential `l₀` approximation `\mathcal{P}_\gamma`,
  its asymptotic limit, and its first-order Taylor majorizer.
- `logDetCost`, `logDetCost_eq_log_det_pcrlbMatrix`, `gradLogDetCost`,
  `hasDerivAt_logDetCost_update`, `hasFDerivAt_logDetCost`, `trueHessianLogDetCost`,
  `paperHessianLogDetCost`, `hasDerivAt_gradLogDetCost_update`, `trueHessianLogDetCost_isSymm`,
  `trueHessianLogDetCost_posSemidef`, `paperHessianLogDetCost_ne_trueHessian`: first- and
  second-order calculus of `F_u` and Erratum 1 refuting the paper's Hessian formula.
- `quadLogDetSurr`, `mmCost`, `mmSurrogate`, `isMajorizerOn_quadLogDetSurr_of_hessian_le`,
  `isMajorizerOn_mmSurrogate_of_hessian_le`,
  `not_isMajorizerOn_quadLogDetSurr_of_local_hessian_le`: global MM majorization when `T`
  dominates the true Hessian across the convex feasible set, plus a counterexample showing
  single-point dominance `T ⪰ H_u(uCur)` is insufficient.
- `admmAugLag`, `admmAugLag_eq_admmAugLagrangian_add`, `admmLinearTermPaper`,
  `admmLinearTermRepaired`, `uUpdateClosedForm`, `vUpdateClosedForm`, `zUpdate`,
  `isMinOn_uUpdateClosedForm`, `admmLinearTermPaper_not_isMinOn`, `isMinOn_vUpdateClosedForm`,
  `remark1_admm_cost_increases_repaired`, `remark1_admm_augLag_increases_paper`,
  `uUpdateClosedForm_diagonal_eq`: ADMM subproblem optimality, Erratum 2 (missing `+ ρ_a uCur`),
  Erratum 3 (non-monotonicity in Remark 1), and Remark 2 (`T = C_T I`).

## Source correspondence

Compiled `main.tex` (`arXiv:2307.04977v2`):
- Section III-A (`main.tex:713-769`): exponential `l₀` penalty `\mathcal{P}_\gamma` and Taylor
  majorizer `\label{prob2u}`.
- Section III-A.1 (`main.tex:787-837`): quadratic log-det surrogate `\widetilde{\mathcal{G}}_1`,
  gradient, Hessian `\label{Tcondition}`, and combined MM surrogate `\label{surro}`.
- Section III-A.2 (`main.tex:841-968`, `1040-1055`, `1143`): ADMM splitting `\label{prob02u}`,
  augmented Lagrangian `\label{Func_lag0}`, closed-form `u`-, `v`-, `z`-updates `\label{um2}`,
  Remark 1, and Remark 2.

## Formalization Notes

- **Erratum 1 (`main.tex:817`)**: the paper writes `tr(M_m J⁻² M_n)` for the Hessian entry
  `∂²F_u / ∂u_m ∂u_n`; the true Hessian is `tr(J⁻¹ M_m J⁻¹ M_n)`
  (`hasDerivAt_gradLogDetCost_update`), which differs on non-commuting matrices
  (`paperHessianLogDetCost_ne_trueHessian`). Furthermore, single-point dominance
  `T ⪰ H_u(uCur)` (`main.tex:808`) does not imply global majorization on `S_u`
  (`not_isMajorizerOn_quadLogDetSurr_of_local_hessian_le`).
- **Erratum 2 (`main.tex:887`)**: the paper defines `d_m = d_u - ρ_a (v_m - z_m)`, omitting
  `+ ρ_a u^{(k,l)}`; the exact linear term for `\label{um2}` is `d_u + ρ_a (uCur - v_m + z_m)`
  (`isMinOn_uUpdateClosedForm`, `admmLinearTermPaper_not_isMinOn`).
- **Erratum 3 (Remark 1, `main.tex:966-968`, `1143`)**: neither the augmented Lagrangian nor the
  MM surrogate cost is guaranteed non-increasing along ADMM iterations, both for the repaired
  update (`remark1_admm_cost_increases_repaired`) and the literal update
  (`remark1_admm_augLag_increases_paper`).
-/

public section

namespace Papers.arxiv_2307_04977

open PaperLib
open scoped BigOperators InnerProductSpace Matrix

/-! ### Exponential `l₀` Approximation (`main.tex:713-769`) -/

section L0Penalty

/-- Exponential approximation `\mathcal{P}_\gamma(u) = ∑_n (1 - exp(-γ u_n))` of the `l₀`
pseudo-norm (`main.tex:713`). -/
noncomputable def l0Approx {N : ℕ} (γ : ℝ) (u : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, (1 - Real.exp (-γ * u n))

lemma l0Approx_def {N : ℕ} (γ : ℝ) (u : Fin N → ℝ) :
    l0Approx γ u = ∑ n : Fin N, (1 - Real.exp (-γ * u n)) := by rw [l0Approx]

private lemma l0Approx_eq_fun {N : ℕ} (γ : ℝ) :
    l0Approx (N := N) γ = fun u ↦ ∑ n : Fin N, (1 - Real.exp (-γ * u n)) :=
  funext fun u ↦ l0Approx_def γ u

/-- Asymptotic convergence `lim_{γ → ∞} \mathcal{P}_γ(u) = ‖u‖₀` for `u ≥ 0`
(`main.tex:718`). -/
theorem tendsto_l0Approx_atTop {N : ℕ} {u : Fin N → ℝ} (hu : ∀ n, 0 ≤ u n) :
    Filter.Tendsto (fun γ ↦ l0Approx γ u) Filter.atTop
      (nhds ((Finset.univ.filter fun n ↦ u n ≠ 0).card : ℝ)) := by
  have hterm : ∀ n : Fin N,
      Filter.Tendsto (fun γ : ℝ ↦ 1 - Real.exp (-γ * u n)) Filter.atTop
        (nhds (if u n ≠ 0 then (1 : ℝ) else 0)) := by
    intro n
    by_cases hn : u n = 0
    · simp [hn]
    · have hpos : 0 < u n := lt_of_le_of_ne (hu n) (Ne.symm hn)
      have hmul : Filter.Tendsto (fun γ : ℝ ↦ γ * u n) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_mul_const hpos Filter.tendsto_id
      have hneg : Filter.Tendsto (fun γ : ℝ ↦ -γ * u n) Filter.atTop Filter.atBot := by
        simpa only [Function.comp_def, neg_mul] using Filter.tendsto_neg_atTop_atBot.comp hmul
      have hsub : Filter.Tendsto (fun γ : ℝ ↦ 1 - Real.exp (-γ * u n)) Filter.atTop
          (nhds (1 - 0)) := tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hneg)
      simpa [hn] using hsub
  have hsum : ∀ s : Finset (Fin N),
      Filter.Tendsto (fun γ : ℝ ↦ ∑ n ∈ s, (1 - Real.exp (-γ * u n))) Filter.atTop
        (nhds (∑ n ∈ s, if u n ≠ 0 then (1 : ℝ) else 0)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simpa [Finset.sum_insert ha] using (hterm a).add ih
  simp_rw [l0Approx_def]
  convert hsum Finset.univ using 2
  simp [Finset.card_filter]

/-- Monotonicity of `\mathcal{P}_γ` for `0 ≤ γ` (`main.tex:719`). -/
theorem monotoneOn_l0Approx {N : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (s : Set (Fin N → ℝ)) :
    MonotoneOn (l0Approx γ) s := by
  intro u _ v _ huv
  simp only [l0Approx_def]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hmul : -γ * v n ≤ -γ * u n := by nlinarith [huv n]
  linarith [Real.exp_le_exp.mpr hmul]

/-- Concavity of `\mathcal{P}_γ` on `Fin N → ℝ` (`main.tex:719, 762`). -/
theorem concaveOn_l0Approx {N : ℕ} (γ : ℝ) : ConcaveOn ℝ Set.univ (l0Approx (N := N) γ) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [l0Approx_def, smul_eq_mul, Pi.add_apply, Pi.smul_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hexp := convexOn_exp.2 (Set.mem_univ (-γ * u n)) (Set.mem_univ (-γ * v n)) ha hb hab
  have hlin : a * (-γ * u n) + b * (-γ * v n) = -γ * (a * u n + b * v n) := by ring
  simp only [smul_eq_mul] at hexp
  rw [hlin] at hexp
  linarith

/-- Gradient `d_γ(u)_n = γ exp(-γ u_n)` of `\mathcal{P}_γ` (`main.tex:770`). -/
noncomputable def gradL0Approx {N : ℕ} (γ : ℝ) (u : Fin N → ℝ) (n : Fin N) : ℝ :=
  γ * Real.exp (-γ * u n)

lemma gradL0Approx_def {N : ℕ} (γ : ℝ) (u : Fin N → ℝ) :
    gradL0Approx γ u = fun n ↦ γ * Real.exp (-γ * u n) :=
  funext fun n ↦ by rw [gradL0Approx]

@[simp]
lemma gradL0Approx_apply {N : ℕ} (γ : ℝ) (u : Fin N → ℝ) (n : Fin N) :
    gradL0Approx γ u n = γ * Real.exp (-γ * u n) := by rw [gradL0Approx]

/-- Fréchet differentiability of `\mathcal{P}_γ` with gradient `gradL0Approx γ u`
(`main.tex:719, 770`). -/
theorem hasFDerivAt_l0Approx {N : ℕ} (γ : ℝ) (u : Fin N → ℝ) :
    HasFDerivAt (l0Approx γ)
      (∑ n : Fin N,
        gradL0Approx γ u n • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) n) u := by
  have hterm : ∀ n : Fin N,
      HasFDerivAt (fun x : Fin N → ℝ ↦ 1 - Real.exp (-γ * x n))
        (gradL0Approx γ u n • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) n)
        u := by
    intro n
    have hcoord : HasFDerivAt (fun x : Fin N → ℝ ↦ -γ * x n)
        ((-γ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) n) u :=
      (hasFDerivAt_apply n u).const_mul (-γ)
    have hexp := (Real.hasDerivAt_exp (-γ * u n)).comp_hasFDerivAt u hcoord
    have hsub := (hasFDerivAt_const (1 : ℝ) u).fun_sub hexp
    refine hsub.congr_fderiv ?_
    ext v
    simp only [sub_apply, zero_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      gradL0Approx_apply]
    ring
  rw [l0Approx_eq_fun]
  exact HasFDerivAt.fun_sum fun n _ ↦ hterm n

/-- Continuity of `\mathcal{P}_γ` on `Fin N → ℝ` (`main.tex:719`). -/
theorem continuous_l0Approx {N : ℕ} (γ : ℝ) : Continuous (l0Approx (N := N) γ) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasFDerivAt_l0Approx γ u).continuousAt

/-- First-order Taylor surrogate `\widetilde{\mathcal{P}}_γ(u \mid u_{\mathrm{cur}})` of
`\mathcal{P}_γ` with candidate `u` first and anchor `uCur` second (`main.tex:765-766`). -/
noncomputable def l0ApproxSurr {N : ℕ} (γ : ℝ) (u uCur : Fin N → ℝ) : ℝ :=
  l0Approx γ uCur + gradL0Approx γ uCur ⬝ᵥ (u - uCur)

lemma l0ApproxSurr_def {N : ℕ} (γ : ℝ) (u uCur : Fin N → ℝ) :
    l0ApproxSurr γ u uCur = l0Approx γ uCur + gradL0Approx γ uCur ⬝ᵥ (u - uCur) := by
  rw [l0ApproxSurr]

/-- Global majorization of `l0Approx γ` by `l0ApproxSurr γ` on `Set.univ` (`main.tex:763`). -/
theorem isMajorizerOn_l0ApproxSurr {N : ℕ} (γ : ℝ) :
    Optimization.IsMajorizerOn (l0Approx (N := N) γ) (l0ApproxSurr γ) Set.univ := by
  rw [Optimization.isMajorizerOn_iff]
  intro uCur _
  refine ⟨by simp [l0ApproxSurr_def], fun u _ ↦ ?_⟩
  simp only [l0Approx_def, l0ApproxSurr_def, dotProduct, gradL0Approx_apply, Pi.sub_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have h1 := Real.add_one_le_exp (-γ * (u n - uCur n))
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-γ * uCur n)).le
  have hprod : Real.exp (-γ * uCur n) * Real.exp (-γ * (u n - uCur n)) = Real.exp (-γ * u n) := by
    rw [← Real.exp_add]; congr 1; ring
  linarith

end L0Penalty

/-! ### Log-Det Cost, Hessian Erratum 1, and Quadratic MM Surrogate (`main.tex:787-837`) -/

section LogDetSurrogate

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Log-det PCRLB cost `\mathcal{F}_u(u) = -\log\det(J_P + ∑_n u_n M_n)` (`main.tex:667, 797`).
-/
noncomputable def logDetCost {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (u : Fin N → ℝ) : ℝ :=
  -Real.log (JP + ∑ n : Fin N, u n • M n).det

lemma logDetCost_def {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ) (u : Fin N → ℝ) :
    logDetCost JP M u = -Real.log (JP + ∑ n : Fin N, u n • M n).det := by rw [logDetCost]

/-- Exact link between `logDetCost` with `M n = p • Mbar n` and `log det pcrlbMatrix` from
`SystemModel` (`main.tex:667`). -/
theorem logDetCost_eq_log_det_pcrlbMatrix {N : ℕ} (JP : Matrix d d ℝ) (p : ℝ)
    (Mbar : Fin N → Matrix d d ℝ) (u : Fin N → ℝ) :
    logDetCost JP (fun n ↦ p • Mbar n) u = Real.log (pcrlbMatrix JP p u Mbar).det := by
  rw [logDetCost_def, log_det_pcrlbMatrix_eq, totalFIM_def, dataFIM_def, Finset.smul_sum]
  congr 3
  ext i j
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Gradient entry `d_{u,n}(u) = -tr((J_P + ∑_k u_k M_k)⁻¹ M_n)` (`main.tex:797`). -/
noncomputable def gradLogDetCost {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (u : Fin N → ℝ) (n : Fin N) : ℝ :=
  -((JP + ∑ k : Fin N, u k • M k)⁻¹ * M n).trace

lemma gradLogDetCost_def {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (u : Fin N → ℝ) :
    gradLogDetCost JP M u =
      fun n ↦ -((JP + ∑ k : Fin N, u k • M k)⁻¹ * M n).trace :=
  funext fun n ↦ by rw [gradLogDetCost]

@[simp]
lemma gradLogDetCost_apply {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (u : Fin N → ℝ) (n : Fin N) :
    gradLogDetCost JP M u n = -((JP + ∑ k : Fin N, u k • M k)⁻¹ * M n).trace := by
  rw [gradLogDetCost]

omit [Fintype d] [DecidableEq d] in
private lemma sum_update_smul {N : ℕ} (M : Fin N → Matrix d d ℝ) (u : Fin N → ℝ) (n : Fin N)
    (t : ℝ) :
    (∑ k : Fin N, Function.update u n t k • M k) =
      (∑ k : Fin N, u k • M k) + (t - u n) • M n := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n),
    ← Finset.add_sum_erase _ (fun k ↦ u k • M k) (Finset.mem_univ n)]
  have herase :
      ∑ k ∈ Finset.univ.erase n, Function.update u n t k • M k =
        ∑ k ∈ Finset.univ.erase n, u k • M k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [herase, Function.update_self]
  module

/-- Single-coordinate derivative of `logDetCost` at `u` when the total FIM is positive definite
(`main.tex:797`). -/
theorem hasDerivAt_logDetCost_update {N : ℕ} {JP : Matrix d d ℝ} {M : Fin N → Matrix d d ℝ}
    {u : Fin N → ℝ} (hJ : (JP + ∑ k : Fin N, u k • M k).PosDef) (n : Fin N) :
    HasDerivAt (fun t : ℝ ↦ logDetCost JP M (Function.update u n t))
      (gradLogDetCost JP M u n) (u n) := by
  set J := JP + ∑ k : Fin N, u k • M k
  have heq : (fun t : ℝ ↦ logDetCost JP M (Function.update u n t)) =
      fun t : ℝ ↦ -Real.log (J + (t - u n) • M n).det := by
    funext t; simp only [logDetCost_def, sum_update_smul, J, add_assoc]
  rw [heq]
  have hbase := Matrix.hasDerivAt_log_det_add_smul hJ (M n)
  have hcomp := hbase.comp_of_eq (u n) ((hasDerivAt_id (u n)).sub_const (u n)) (sub_self (u n)).symm
  simpa only [Function.comp_def, id_eq, mul_one, gradLogDetCost_apply] using hcomp.fun_neg

section LogDetFDeriv

open scoped Matrix.Norms.Operator

private lemma hasFDerivAt_logDetCost_aux {N : ℕ} {JP : Matrix d d ℝ} {M : Fin N → Matrix d d ℝ}
    {u : Fin N → ℝ} (hJ : (JP + ∑ k : Fin N, u k • M k).PosDef) :
    HasFDerivAt (logDetCost JP M)
      (∑ n : Fin N,
        gradLogDetCost JP M u n • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) n)
      u := by
  let L : (Fin N → ℝ) →L[ℝ] Matrix d d ℝ :=
    ∑ n : Fin N, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) n).smulRight (M n)
  have hL : HasFDerivAt (fun x : Fin N → ℝ ↦ JP + ∑ n : Fin N, x n • M n) L u := by
    have hsum : (fun x : Fin N → ℝ ↦ JP + ∑ n : Fin N, x n • M n) = fun x ↦ JP + L x := by
      funext x
      simp [L, sum_apply, ContinuousLinearMap.smulRight_apply]
    rw [hsum]
    exact L.hasFDerivAt.const_add JP
  have hlog_eq : logDetCost JP M = fun x ↦ -Real.log (JP + ∑ n : Fin N, x n • M n).det :=
    funext fun x ↦ logDetCost_def JP M x
  have hcomp := ((Matrix.hasFDerivAt_log_det_of_posDef hJ).comp u hL).fun_neg
  rw [hlog_eq]
  refine hcomp.congr_fderiv ?_
  ext v
  have hL_v : L v = ∑ n : Fin N, v n • M n := by
    simp [L, sum_apply, ContinuousLinearMap.smulRight_apply]
  have hright :
      (∑ n : Fin N,
        gradLogDetCost JP M u n • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) n)
          v =
        ∑ n : Fin N, -((JP + ∑ k : Fin N, u k • M k)⁻¹ * M n).trace * v n := by
    simp [sum_apply, smul_apply, gradLogDetCost_apply]
  change -((JP + ∑ k : Fin N, u k • M k)⁻¹ * L v).trace = _
  rw [hL_v, hright, Matrix.mul_sum, Matrix.trace_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

end LogDetFDeriv

/-- Fréchet differentiability of `logDetCost` at any `u` where `JP + ∑_k u_k M_k` is positive
definite (`main.tex:797`). -/
theorem hasFDerivAt_logDetCost {N : ℕ} {JP : Matrix d d ℝ} {M : Fin N → Matrix d d ℝ}
    {u : Fin N → ℝ} (hJ : (JP + ∑ k : Fin N, u k • M k).PosDef) :
    HasFDerivAt (logDetCost JP M)
      (∑ n : Fin N,
        gradLogDetCost JP M u n • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) n)
      u :=
  hasFDerivAt_logDetCost_aux hJ

/-- True Hessian matrix `H_{u,m,n}(u) = tr(J(u)⁻¹ M_m J(u)⁻¹ M_n)` of `logDetCost`
(`main.tex:817` corrected). -/
noncomputable def trueHessianLogDetCost {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (u : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun m n ↦
    ((JP + ∑ k : Fin N, u k • M k)⁻¹ * M m * (JP + ∑ k : Fin N, u k • M k)⁻¹ * M n).trace

lemma trueHessianLogDetCost_def {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (u : Fin N → ℝ) :
    trueHessianLogDetCost JP M u = Matrix.of fun m n ↦
      ((JP + ∑ k : Fin N, u k • M k)⁻¹ * M m *
        (JP + ∑ k : Fin N, u k • M k)⁻¹ * M n).trace := by
  rw [trueHessianLogDetCost]

@[simp]
lemma trueHessianLogDetCost_apply {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (u : Fin N → ℝ) (m n : Fin N) :
    trueHessianLogDetCost JP M u m n =
      ((JP + ∑ k : Fin N, u k • M k)⁻¹ * M m *
        (JP + ∑ k : Fin N, u k • M k)⁻¹ * M n).trace := by
  rw [trueHessianLogDetCost_def, Matrix.of_apply]

/-- Paper's claimed Hessian matrix `tr(M_m J(u)⁻² M_n)` at `main.tex:817`. -/
noncomputable def paperHessianLogDetCost {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (u : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun m n ↦
    (M m * ((JP + ∑ k : Fin N, u k • M k)⁻¹ * (JP + ∑ k : Fin N, u k • M k)⁻¹) * M n).trace

lemma paperHessianLogDetCost_def {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (u : Fin N → ℝ) :
    paperHessianLogDetCost JP M u = Matrix.of fun m n ↦
      (M m * ((JP + ∑ k : Fin N, u k • M k)⁻¹ * (JP + ∑ k : Fin N, u k • M k)⁻¹) *
        M n).trace := by
  rw [paperHessianLogDetCost]

@[simp]
lemma paperHessianLogDetCost_apply {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (u : Fin N → ℝ) (m n : Fin N) :
    paperHessianLogDetCost JP M u m n =
      (M m * ((JP + ∑ k : Fin N, u k • M k)⁻¹ * (JP + ∑ k : Fin N, u k • M k)⁻¹) *
        M n).trace := by
  rw [paperHessianLogDetCost_def, Matrix.of_apply]

/-- Second partial derivative `∂²F_u / ∂u_m ∂u_n` equals `trueHessianLogDetCost`
(`main.tex:817` corrected). -/
theorem hasDerivAt_gradLogDetCost_update {N : ℕ} {JP : Matrix d d ℝ} {M : Fin N → Matrix d d ℝ}
    {u : Fin N → ℝ} (hJ : (JP + ∑ k : Fin N, u k • M k).PosDef) (m n : Fin N) :
    HasDerivAt (fun t : ℝ ↦ gradLogDetCost JP M (Function.update u m t) n)
      (trueHessianLogDetCost JP M u m n) (u m) := by
  set J := JP + ∑ k : Fin N, u k • M k
  have hcurve : ∀ i j,
      HasDerivAt (fun t : ℝ ↦ (JP + ∑ k : Fin N, Function.update u m t k • M k) i j)
        (M m i j) (u m) := fun i j ↦ by
    have heq : (fun t : ℝ ↦ (JP + ∑ k : Fin N, Function.update u m t k • M k) i j) =
        fun t : ℝ ↦ J i j + (t - u m) * M m i j := by
      funext t; simp [sum_update_smul, J, add_assoc]
    rw [heq]
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id (u m)).sub_const (u m)).mul_const (M m i j)).const_add (J i j)
  have hJ_at : (JP + ∑ k : Fin N, Function.update u m (u m) k • M k).PosDef := by
    simpa [Function.update_eq_self] using hJ
  have hinv : ∀ i j,
      HasDerivAt
        (fun t : ℝ ↦ ((JP + ∑ k : Fin N, Function.update u m t k • M k)⁻¹) i j)
        (-(J⁻¹ * M m * J⁻¹) i j) (u m) := fun i j ↦ by
    simpa [Function.update_eq_self, J] using Matrix.hasDerivAt_inv_entry_of_posDef hcurve hJ_at i j
  have htr :
      HasDerivAt
        (fun t : ℝ ↦ -((JP + ∑ k : Fin N, Function.update u m t k • M k)⁻¹ * M n).trace)
        (-(∑ i : d, ∑ j : d, (-(J⁻¹ * M m * J⁻¹) i j) * M n j i)) (u m) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hinv i j).mul_const (M n j i)).fun_neg
  refine htr.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · simp [gradLogDetCost_apply]
  · simp only [trueHessianLogDetCost_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, J]
    simp [Finset.sum_mul]

/-- Symmetry of the true Hessian `trueHessianLogDetCost` (`trace (A B) = trace (B A)`). -/
theorem trueHessianLogDetCost_isSymm {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (u : Fin N → ℝ) :
    (trueHessianLogDetCost JP M u).IsSymm := by
  ext m n
  simp only [Matrix.transpose_apply, trueHessianLogDetCost_apply]
  rw [Matrix.mul_assoc ((JP + ∑ k : Fin N, u k • M k)⁻¹ * M n) _ (M m),
    Matrix.trace_mul_comm ((JP + ∑ k : Fin N, u k • M k)⁻¹ * M n) _]
  simp only [Matrix.mul_assoc]

/-- Positive semidefiniteness of the true Hessian `trueHessianLogDetCost` when `J(u)` is positive
definite and every `M n` is Hermitian (symmetric). -/
theorem trueHessianLogDetCost_posSemidef {N : ℕ} {JP : Matrix d d ℝ} {M : Fin N → Matrix d d ℝ}
    {u : Fin N → ℝ} (hJ : (JP + ∑ k : Fin N, u k • M k).PosDef)
    (hM : ∀ n, (M n).IsHermitian) :
    (trueHessianLogDetCost JP M u).PosSemidef := by
  set J := JP + ∑ k : Fin N, u k • M k
  set S := Matrix.posSemidefRpow (-1 / 2 : ℝ) J
  have hS_symm : S.IsSymm := Matrix.isSymm_posSemidefRpow (-1 / 2) J
  have hSS : S * S = Matrix.posSemidefRpow (-1 : ℝ) J := by
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hJ.posSemidef]; congr 1; norm_num
  have hJinv : S * S = J⁻¹ := by
    rw [hSS]
    refine (Matrix.inv_eq_left_inv ?_).symm
    calc Matrix.posSemidefRpow (-1 : ℝ) J * J
        = Matrix.posSemidefRpow (-1 : ℝ) J * Matrix.posSemidefRpow 1 J := by
          rw [Matrix.posSemidefRpow_one hJ.isHermitian]
      _ = Matrix.posSemidefRpow (-1 + 1 : ℝ) J :=
          Matrix.posSemidefRpow_mul_posSemidefRpow hJ.posSemidef (-1) 1
      _ = 1 := by
          rw [show (-1 + 1 : ℝ) = 0 by norm_num]
          exact Matrix.posSemidefRpow_zero_of_posDef hJ
  let B : Fin N → Matrix d d ℝ := fun m ↦ S * M m * S
  have hB_symm : ∀ m, (B m).IsSymm := fun m ↦ by
    change (S * M m * S)ᵀ = S * M m * S
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hS_symm.eq, (hM m).isSymm.eq, Matrix.mul_assoc]
  have hH_entry : ∀ m n : Fin N, trueHessianLogDetCost JP M u m n = (B m * B n).trace := by
    intro m n
    rw [trueHessianLogDetCost_apply]
    change (J⁻¹ * M m * J⁻¹ * M n).trace = (S * M m * S * (S * M n * S)).trace
    calc (J⁻¹ * M m * J⁻¹ * M n).trace
        = (S * (S * M m * (S * S) * M n)).trace := by
          rw [← hJinv]; simp only [Matrix.mul_assoc]
      _ = (S * M m * (S * S) * M n * S).trace := by rw [Matrix.trace_mul_comm]
      _ = (S * M m * S * (S * M n * S)).trace := by simp only [Matrix.mul_assoc]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (trueHessianLogDetCost_isSymm JP M u), fun x ↦ ?_⟩
  let C : Matrix d d ℝ := ∑ m : Fin N, x m • B m
  have hC_symm : Cᵀ = C := by
    simp only [C, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [(hB_symm m).eq]
  have hquad : star x ⬝ᵥ (trueHessianLogDetCost JP M u *ᵥ x) = (Cᵀ * C).trace := by
    rw [hC_symm]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, hH_entry]
    have hCC : (C * C).trace = ∑ m : Fin N, ∑ n : Fin N, x m * (x n * (B m * B n).trace) := by
      simp only [C, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hCC]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hquad]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  simpa only [sq] using mul_self_nonneg (C j i)

private lemma vecMulVec_posSemidef {ι : Type*} [Finite ι] (v : ι → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by ext i j; simp [Matrix.vecMulVec_apply, mul_comm]),
    fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
  have hsq : (∑ i : ι, x i * ∑ j : ι, (v i * v j) * x j) = (∑ i : ι, x i * v i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq]
  exact sq_nonneg _

/-- **Erratum 1 (`main.tex:817`)**: `paperHessianLogDetCost` differs from `trueHessianLogDetCost`
on a concrete 4×4 positive-definite instance with `u ∈ snSimplexSet 2 1` (`snBinarySet 2 1`):
`9 / 16 ≠ 10 / 16`. -/
theorem paperHessianLogDetCost_ne_trueHessian :
    let JP : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      Matrix.diagonal fun i ↦ if i = (0, 1) then (2 : ℝ) else 1
    let v : Fin 2 × Fin 2 → ℝ := fun i ↦ if i.1 = 0 then (1 : ℝ) else 0
    let M : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      fun n ↦ if n = 0 then Matrix.vecMulVec v v else JP
    let u : Fin 2 → ℝ := fun n ↦ if n = 0 then 0 else 1
    JP.PosDef ∧ (∀ n, (M n).PosSemidef) ∧ u ∈ snSimplexSet 2 1 ∧ u ∈ snBinarySet 2 1 ∧
      trueHessianLogDetCost JP M u 0 0 = 9 / 16 ∧
      paperHessianLogDetCost JP M u 0 0 = 10 / 16 ∧
      paperHessianLogDetCost JP M u ≠ trueHessianLogDetCost JP M u := by
  intro JP v M u
  have hJP : JP.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by split_ifs <;> norm_num
  have hM : ∀ n, (M n).PosSemidef := fun n ↦ by
    fin_cases n
    · simpa [M] using vecMulVec_posSemidef v
    · simpa [M] using hJP.posSemidef
  have hu_sum : ∑ n : Fin 2, u n = 1 := by simp [Fin.sum_univ_two, u]
  have hu_simp : u ∈ snSimplexSet 2 1 :=
    mem_snSimplexSet_iff.mpr ⟨hu_sum, fun n ↦ by fin_cases n <;> simp [u]⟩
  have hu_bin : u ∈ snBinarySet 2 1 :=
    mem_snBinarySet_iff.mpr ⟨le_of_eq hu_sum, fun n ↦ by fin_cases n <;> simp [u]⟩
  have hJ_eq : JP + ∑ k : Fin 2, u k • M k =
      Matrix.diagonal fun i : Fin 2 × Fin 2 ↦ if i = (0, 1) then (4 : ℝ) else 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [u, M, JP] <;> norm_num
  have hJinv : (JP + ∑ k : Fin 2, u k • M k)⁻¹ =
      Matrix.diagonal fun i : Fin 2 × Fin 2 ↦ if i = (0, 1) then (1 / 4 : ℝ) else 1 / 2 := by
    rw [hJ_eq]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have htrue : trueHessianLogDetCost JP M u 0 0 = 9 / 16 := by
    rw [trueHessianLogDetCost_apply, hJinv]
    simp [M, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, v]
    norm_num
  have hpaper : paperHessianLogDetCost JP M u 0 0 = 10 / 16 := by
    rw [paperHessianLogDetCost_apply, hJinv]
    simp [M, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, v]
    norm_num
  refine ⟨hJP, hM, hu_simp, hu_bin, htrue, hpaper, fun h ↦ ?_⟩
  have hentry := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) h
  linarith

/-- Quadratic surrogate `\widetilde{\mathcal{G}}_1(u \mid u_{\mathrm{cur}})` of `logDetCost`
with candidate `u` first and anchor `uCur` second (`main.tex:788-789`). -/
noncomputable def quadLogDetSurr {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (T : Matrix (Fin N) (Fin N) ℝ) (u uCur : Fin N → ℝ) : ℝ :=
  logDetCost JP M uCur + gradLogDetCost JP M uCur ⬝ᵥ (u - uCur) +
    (1 / 2 : ℝ) * ((u - uCur) ⬝ᵥ (T *ᵥ (u - uCur)))

lemma quadLogDetSurr_def {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (T : Matrix (Fin N) (Fin N) ℝ) (u uCur : Fin N → ℝ) :
    quadLogDetSurr JP M T u uCur =
      logDetCost JP M uCur + gradLogDetCost JP M uCur ⬝ᵥ (u - uCur) +
        (1 / 2 : ℝ) * ((u - uCur) ⬝ᵥ (T *ᵥ (u - uCur))) := by
  rw [quadLogDetSurr]

/-- Combined MM objective `F_u(u) + ρ \mathcal{P}_γ(u)` for relaxed SN selection
(`\label{prob1u}`, `main.tex:735`). -/
noncomputable def mmCost {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (ρ γ : ℝ) (u : Fin N → ℝ) : ℝ :=
  logDetCost JP M u + ρ * l0Approx γ u

lemma mmCost_def {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ) (ρ γ : ℝ)
    (u : Fin N → ℝ) :
    mmCost JP M ρ γ u = logDetCost JP M u + ρ * l0Approx γ u := by rw [mmCost]

/-- Combined MM surrogate `\mathcal{G}(u) = \widetilde{\mathcal{G}}_1(u \mid u_{\mathrm{cur}}) +
ρ \widetilde{\mathcal{P}}_γ(u \mid u_{\mathrm{cur}})` (`main.tex:835`). -/
noncomputable def mmSurrogate {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (ρ γ : ℝ) (T : Matrix (Fin N) (Fin N) ℝ) (u uCur : Fin N → ℝ) : ℝ :=
  quadLogDetSurr JP M T u uCur + ρ * l0ApproxSurr γ u uCur

lemma mmSurrogate_def {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ) (ρ γ : ℝ)
    (T : Matrix (Fin N) (Fin N) ℝ) (u uCur : Fin N → ℝ) :
    mmSurrogate JP M ρ γ T u uCur =
      quadLogDetSurr JP M T u uCur + ρ * l0ApproxSurr γ u uCur := by rw [mmSurrogate]

/-- Global MM majorization of `logDetCost` by `quadLogDetSurr` on a convex set `S`, assuming the
quadratic form of `T` dominates the true Hessian everywhere on `S`. -/
theorem isMajorizerOn_quadLogDetSurr_of_quad_le {N : ℕ} {JP : Matrix d d ℝ}
    {M : Fin N → Matrix d d ℝ} {T : Matrix (Fin N) (Fin N) ℝ} {S : Set (Fin N → ℝ)}
    (hS : Convex ℝ S) (hpd : ∀ w ∈ S, (JP + ∑ n : Fin N, w n • M n).PosDef)
    (hdom : ∀ w ∈ S, ∀ v : Fin N → ℝ,
      v ⬝ᵥ (trueHessianLogDetCost JP M w *ᵥ v) ≤ v ⬝ᵥ (T *ᵥ v)) :
    Optimization.IsMajorizerOn (logDetCost JP M) (quadLogDetSurr JP M T) S := by
  rw [Optimization.isMajorizerOn_iff]
  intro uCur huCur
  refine ⟨by simp [quadLogDetSurr_def], fun u hu ↦ ?_⟩
  let v : Fin N → ℝ := u - uCur
  let w : ℝ → Fin N → ℝ := fun t ↦ uCur + t • v
  let J : ℝ → Matrix d d ℝ := fun t ↦ JP + ∑ n : Fin N, w t n • M n
  let Δ : Matrix d d ℝ := ∑ n : Fin N, v n • M n
  have hJ_eq : ∀ t : ℝ, J t = J 0 + t • Δ := fun t ↦ by
    ext i j
    simp only [J, w, Δ, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
    rw [add_assoc]
  have hw_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, w t ∈ S := fun t ht ↦ by
    have hconv : (1 - t) • uCur + t • u = w t := by ext n; simp [w, v]; ring
    rw [← hconv]
    exact hS huCur hu (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let φ : ℝ → ℝ := fun t ↦ logDetCost JP M (w t)
  let φ' : ℝ → ℝ := fun t ↦ -((J t)⁻¹ * Δ).trace
  let ψ' : ℝ → ℝ := fun t ↦ φ' 0 + t * (v ⬝ᵥ (T *ᵥ v)) - φ' t
  let ψ : ℝ → ℝ := fun t ↦ φ 0 + t * φ' 0 + (t ^ 2 / 2) * (v ⬝ᵥ (T *ᵥ v)) - φ t
  have hcurve : ∀ t i j, HasDerivAt (fun s ↦ J s i j) (Δ i j) t := fun t i j ↦ by
    have hfn : (fun s ↦ J s i j) = fun s ↦ J 0 i j + s * Δ i j := by
      funext s; simp [hJ_eq s]
    rw [hfn]
    simpa only [id_eq, one_mul] using ((hasDerivAt_id t).mul_const (Δ i j)).const_add (J 0 i j)
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hlog := Matrix.hasDerivAt_log_det_comp_of_posDef (hcurve t) (hpd (w t) (hw_mem t ht))
    simpa only [φ, φ', logDetCost_def, J] using hlog.fun_neg
  have hφ'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ' (v ⬝ᵥ (trueHessianLogDetCost JP M (w t) *ᵥ v)) t := fun t ht ↦ by
    have hJt := hpd (w t) (hw_mem t ht)
    have hinv : ∀ i j, HasDerivAt (fun s ↦ (J s)⁻¹ i j) (-((J t)⁻¹ * Δ * (J t)⁻¹) i j) t :=
      fun i j ↦ Matrix.hasDerivAt_inv_entry_of_posDef (hcurve t) hJt i j
    have htr : HasDerivAt φ'
        (-(∑ i : d, ∑ j : d, (-((J t)⁻¹ * Δ * (J t)⁻¹) i j) * Δ j i)) t := by
      simpa only [φ', Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] using
        (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
          (hinv i j).mul_const (Δ j i)).fun_neg
    refine htr.congr_deriv ?_
    have htr_eq : -(∑ i : d, ∑ j : d, (-((J t)⁻¹ * Δ * (J t)⁻¹) i j) * Δ j i) =
        ((J t)⁻¹ * Δ * (J t)⁻¹ * Δ).trace := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    rw [htr_eq]
    dsimp only [J, Δ]
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, dotProduct, Matrix.mulVec,
      trueHessianLogDetCost_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  have hψ'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt ψ' (v ⬝ᵥ (T *ᵥ v) - v ⬝ᵥ (trueHessianLogDetCost JP M (w t) *ᵥ v)) t :=
    fun t ht ↦ by
      have hd := ((hasDerivAt_const t (φ' 0)).fun_add
        ((hasDerivAt_id t).mul_const (v ⬝ᵥ (T *ᵥ v)))).fun_sub (hφ'_deriv t ht)
      exact hd.congr_deriv (by simp)
  have hψ'_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ' t := by
    have hmono : MonotoneOn ψ' (Set.Icc (0 : ℝ) 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t ht ↦ (hψ'_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hψ'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hψ'_deriv t (interior_subset ht)).deriv]
          exact sub_nonneg.mpr (hdom (w t) (hw_mem t (interior_subset ht)) v))
    intro t ht
    rw [show (0 : ℝ) = ψ' 0 by simp [ψ']]
    exact hmono (Set.left_mem_Icc.mpr zero_le_one) ht ht.1
  have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * (v ⬝ᵥ (T *ᵥ v)))
        (t * (v ⬝ᵥ (T *ᵥ v))) t :=
      (((hasDerivAt_pow 2 t).div_const 2).mul_const (v ⬝ᵥ (T *ᵥ v))).congr_deriv (by ring)
    have hd := (((hasDerivAt_const t (φ 0)).fun_add
      ((hasDerivAt_id t).mul_const (φ' 0))).fun_add hsq).fun_sub (hφ_deriv t ht)
    exact hd.congr_deriv (by simp [ψ'])
  have hψ_mono : MonotoneOn ψ (Set.Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hψ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hψ_deriv t (interior_subset ht)).deriv]
        exact hψ'_nonneg t (interior_subset ht))
  have h01 := hψ_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  have hw0 : w 0 = uCur := by ext n; simp [w]
  have hw1 : w 1 = u := by ext n; simp [w, v]
  have hφ'0 : φ' 0 = gradLogDetCost JP M uCur ⬝ᵥ v := by
    simp only [φ', Δ, J, hw0, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul, dotProduct, gradLogDetCost_apply]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = quadLogDetSurr JP M T u uCur - logDetCost JP M u := by
    simp only [ψ, φ, hw0, hw1, hφ'0, one_mul, one_pow, one_div, quadLogDetSurr_def, v]
  rw [hψ0, hψ1] at h01
  linarith

/-- Global MM majorization of `logDetCost` by `quadLogDetSurr` on a convex set `S`, under
Loewner Hessian dominance `T - H_u(w) ⪰ 0` for all `w ∈ S` (`main.tex:808` repaired). -/
theorem isMajorizerOn_quadLogDetSurr_of_hessian_le {N : ℕ} {JP : Matrix d d ℝ}
    {M : Fin N → Matrix d d ℝ} {T : Matrix (Fin N) (Fin N) ℝ} {S : Set (Fin N → ℝ)}
    (hS : Convex ℝ S) (hpd : ∀ w ∈ S, (JP + ∑ n : Fin N, w n • M n).PosDef)
    (hdom : ∀ w ∈ S, (T - trueHessianLogDetCost JP M w).PosSemidef) :
    Optimization.IsMajorizerOn (logDetCost JP M) (quadLogDetSurr JP M T) S := by
  refine isMajorizerOn_quadLogDetSurr_of_quad_le hS hpd fun w hw v ↦ ?_
  have hquad := (hdom w hw).dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hquad
  linarith

/-- Global MM majorization of `mmCost` by `mmSurrogate` on a convex set `S` when `0 ≤ ρ` and
`T - H_u(w) ⪰ 0` across `S` (`main.tex:835`). -/
theorem isMajorizerOn_mmSurrogate_of_hessian_le {N : ℕ} {JP : Matrix d d ℝ}
    {M : Fin N → Matrix d d ℝ} {ρ γ : ℝ} (hρ : 0 ≤ ρ) {T : Matrix (Fin N) (Fin N) ℝ}
    {S : Set (Fin N → ℝ)} (hS : Convex ℝ S)
    (hpd : ∀ w ∈ S, (JP + ∑ n : Fin N, w n • M n).PosDef)
    (hdom : ∀ w ∈ S, (T - trueHessianLogDetCost JP M w).PosSemidef) :
    Optimization.IsMajorizerOn (mmCost JP M ρ γ) (mmSurrogate JP M ρ γ T) S := by
  have hq := isMajorizerOn_quadLogDetSurr_of_hessian_le hS hpd hdom
  have hl := isMajorizerOn_l0ApproxSurr (N := N) γ
  rw [Optimization.isMajorizerOn_iff] at hq hl ⊢
  intro uCur huCur
  refine ⟨by simp [mmSurrogate_def, mmCost_def, (hq uCur huCur).1, (hl uCur (Set.mem_univ _)).1],
    fun u hu ↦ ?_⟩
  have h1 := (hq uCur huCur).2 u hu
  have h2 := mul_le_mul_of_nonneg_left ((hl uCur (Set.mem_univ _)).2 u (Set.mem_univ _)) hρ
  simp only [mmSurrogate_def, mmCost_def]
  linarith

/-- **Gap in `main.tex:808`**: dominating the Hessian at a single anchor `uCur` (`T ⪰ H_u(uCur)`)
is insufficient for global majorization on `snSimplexSet 2 1`. On `d = Fin 1`, `JP = 1`,
`M₀ = 9 • 1`, `M₁ = 0`, `T = 1` satisfies `(T - H_u(uCur)).PosDef` at `uCur = ![1, 0]`, yet
`quadLogDetSurr JP M T u uCur = 19 / 10 - Real.log 10 < 0 = logDetCost JP M u` at
`u = ![0, 1]`. -/
theorem not_isMajorizerOn_quadLogDetSurr_of_local_hessian_le :
    let JP : Matrix (Fin 1) (Fin 1) ℝ := 1
    let M : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun n ↦ if n = 0 then (9 : ℝ) • 1 else 0
    let T : Matrix (Fin 2) (Fin 2) ℝ := 1
    let uCur : Fin 2 → ℝ := fun n ↦ if n = 0 then 1 else 0
    let u : Fin 2 → ℝ := fun n ↦ if n = 0 then 0 else 1
    JP.PosDef ∧ (∀ n, (M n).PosSemidef) ∧ T.PosDef ∧
      uCur ∈ snSimplexSet 2 1 ∧ u ∈ snSimplexSet 2 1 ∧
      (T - trueHessianLogDetCost JP M uCur).PosDef ∧
      quadLogDetSurr JP M T u uCur < logDetCost JP M u ∧
      ¬ Optimization.IsMajorizerOn (logDetCost JP M) (quadLogDetSurr JP M T)
        (snSimplexSet 2 1) := by
  intro JP M T uCur u
  have hM : ∀ n, (M n).PosSemidef := fun n ↦ by
    fin_cases n
    · simpa [M] using Matrix.PosSemidef.one.smul (by norm_num)
    · simpa [M] using Matrix.PosSemidef.zero
  have huCur : uCur ∈ snSimplexSet 2 1 :=
    mem_snSimplexSet_iff.mpr ⟨by simp [uCur], fun n ↦ by fin_cases n <;> simp [uCur]⟩
  have hu : u ∈ snSimplexSet 2 1 :=
    mem_snSimplexSet_iff.mpr ⟨by simp [u], fun n ↦ by fin_cases n <;> simp [u]⟩
  have hJ_uCur : JP + ∑ k : Fin 2, uCur k • M k = (10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; simp [uCur, M, JP]; ring
  have hJ_u : JP + ∑ k : Fin 2, u k • M k = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; simp [u, M, JP]
  have hJinv_uCur : (JP + ∑ k : Fin 2, uCur k • M k)⁻¹ =
      (1 / 10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hJ_uCur]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hH_eq : trueHessianLogDetCost JP M uCur =
      Matrix.diagonal fun n : Fin 2 ↦ if n = 0 then (81 / 100 : ℝ) else 0 := by
    ext m n
    rw [trueHessianLogDetCost_apply, hJinv_uCur]
    fin_cases m <;> fin_cases n <;> simp [M, Matrix.trace, Matrix.diag_apply]; norm_num
  have hdiff_pd : (T - trueHessianLogDetCost JP M uCur).PosDef := by
    have hdiag : T - trueHessianLogDetCost JP M uCur =
        Matrix.diagonal fun n : Fin 2 ↦ if n = 0 then (19 / 100 : ℝ) else 1 := by
      rw [hH_eq]; ext m n; fin_cases m <;> fin_cases n <;> simp [T]; norm_num
    rw [hdiag, Matrix.posDef_diagonal_iff]
    intro n; fin_cases n <;> norm_num
  have hgrad0 : gradLogDetCost JP M uCur 0 = -9 / 10 := by
    rw [gradLogDetCost_apply, hJinv_uCur]; simp [M, Matrix.trace, Matrix.diag_apply]; norm_num
  have hgrad1 : gradLogDetCost JP M uCur 1 = 0 := by
    rw [gradLogDetCost_apply, hJinv_uCur]; simp [M]
  have hcost_u : logDetCost JP M u = 0 := by
    rw [logDetCost_def, hJ_u, Matrix.det_one, Real.log_one, neg_zero]
  have hcost_uCur : logDetCost JP M uCur = -Real.log 10 := by
    rw [logDetCost_def, hJ_uCur, Matrix.det_smul, Matrix.det_one]; simp
  have hsurr : quadLogDetSurr JP M T u uCur = -Real.log 10 + 19 / 10 := by
    rw [quadLogDetSurr_def, hcost_uCur]
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, hgrad0, hgrad1, u, uCur, T,
      Matrix.mulVec, Matrix.one_apply]
    norm_num; ring
  have hlog10 : (2 : ℝ) < Real.log 10 := by
    rw [← Real.exp_lt_exp]
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [Real.exp_log (by norm_num), hexp2]
    nlinarith [Real.exp_pos 1]
  have hlt : quadLogDetSurr JP M T u uCur < logDetCost JP M u := by
    rw [hsurr, hcost_u]; linarith
  exact ⟨Matrix.PosDef.one, hM, Matrix.PosDef.one, huCur, hu, hdiff_pd, hlt,
    fun hmaj ↦ hlt.not_ge (hmaj.le_surrogate huCur hu)⟩

end LogDetSurrogate

/-! ### ADMM Augmented Lagrangian, Updates, Errata 2–3, and Remark 2 (`main.tex:841-1055`) -/

section ADMMUpdates

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- ADMM augmented Lagrangian `\mathcal{L}(u, v, z)` with scaled dual variable `z`
(`main.tex:858-860`). -/
noncomputable def admmAugLag {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (ρ γ : ℝ) (T : Matrix (Fin N) (Fin N) ℝ) (uCur : Fin N → ℝ) (ρa : ℝ)
    (u v z : Fin N → ℝ) : ℝ :=
  quadLogDetSurr JP M T u uCur + ρ * l0ApproxSurr γ v uCur +
    (ρa / 2) * ∑ n : Fin N, (u n - v n + z n) ^ 2

lemma admmAugLag_def {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (ρ γ : ℝ) (T : Matrix (Fin N) (Fin N) ℝ) (uCur : Fin N → ℝ) (ρa : ℝ)
    (u v z : Fin N → ℝ) :
    admmAugLag JP M ρ γ T uCur ρa u v z =
      quadLogDetSurr JP M T u uCur + ρ * l0ApproxSurr γ v uCur +
        (ρa / 2) * ∑ n : Fin N, (u n - v n + z n) ^ 2 := by
  rw [admmAugLag]

/-- Exact bridge between `admmAugLag` and `ADMM.admmAugLagrangian` from
`PaperLib.Optimization.ADMM.Basic`, with unscaled dual multiplier `λ = ρa • z`. -/
theorem admmAugLag_eq_admmAugLagrangian_add {N : ℕ} (JP : Matrix d d ℝ)
    (M : Fin N → Matrix d d ℝ) (ρ γ : ℝ) (T : Matrix (Fin N) (Fin N) ℝ) (uCur : Fin N → ℝ)
    (ρa : ℝ) (u v z : EuclideanSpace ℝ (Fin N)) :
    ((admmAugLag JP M ρ γ T uCur ρa u.ofLp v.ofLp z.ofLp : ℝ) : EReal) =
      ADMM.admmAugLagrangian
        (fun x : EuclideanSpace ℝ (Fin N) ↦ ((quadLogDetSurr JP M T x.ofLp uCur : ℝ) : EReal))
        (fun y : EuclideanSpace ℝ (Fin N) ↦ ((ρ * l0ApproxSurr γ y.ofLp uCur : ℝ) : EReal))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) 0 ρa u v (ρa • z) +
        (((ρa / 2) * ‖z‖ ^ 2 : ℝ) : EReal) := by
  rw [ADMM.admmAugLagrangian_eq]
  simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero, ← add_assoc, ← EReal.coe_add,
    EReal.coe_eq_coe_iff, admmAugLag_def]
  have hlin : u + -v = u - v := (sub_eq_add_neg u v).symm
  rw [hlin, real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [star_trivial, dotProduct, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  have hcross : ∑ n : Fin N, (u.ofLp n - v.ofLp n + z.ofLp n) ^ 2 =
      ∑ n : Fin N, (u.ofLp n - v.ofLp n) ^ 2 +
        2 * ∑ n : Fin N, (u.ofLp n - v.ofLp n) * z.ofLp n +
        ∑ n : Fin N, (z.ofLp n) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hcross]
  ring

/-- Paper's claimed linear term `d_m = d_u - ρ_a (v - z)` at `main.tex:887` (missing
`+ ρ_a uCur`). -/
noncomputable def admmLinearTermPaper {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (uCur : Fin N → ℝ) (ρa : ℝ) (v z : Fin N → ℝ) (n : Fin N) : ℝ :=
  gradLogDetCost JP M uCur n - ρa * (v n - z n)

lemma admmLinearTermPaper_def {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (uCur : Fin N → ℝ) (ρa : ℝ) (v z : Fin N → ℝ) :
    admmLinearTermPaper JP M uCur ρa v z =
      fun n ↦ gradLogDetCost JP M uCur n - ρa * (v n - z n) :=
  funext fun n ↦ by rw [admmLinearTermPaper]

@[simp]
lemma admmLinearTermPaper_apply {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (uCur : Fin N → ℝ) (ρa : ℝ) (v z : Fin N → ℝ) (n : Fin N) :
    admmLinearTermPaper JP M uCur ρa v z n = gradLogDetCost JP M uCur n - ρa * (v n - z n) := by
  rw [admmLinearTermPaper]

/-- Repaired linear term `d_m = d_u + ρ_a (uCur - v + z)` for the `u`-subproblem `\label{um2}`
(`main.tex:887` repaired). -/
noncomputable def admmLinearTermRepaired {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (uCur : Fin N → ℝ) (ρa : ℝ) (v z : Fin N → ℝ) (n : Fin N) : ℝ :=
  gradLogDetCost JP M uCur n + ρa * (uCur n - v n + z n)

lemma admmLinearTermRepaired_def {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (uCur : Fin N → ℝ) (ρa : ℝ) (v z : Fin N → ℝ) :
    admmLinearTermRepaired JP M uCur ρa v z =
      fun n ↦ gradLogDetCost JP M uCur n + ρa * (uCur n - v n + z n) :=
  funext fun n ↦ by rw [admmLinearTermRepaired]

@[simp]
lemma admmLinearTermRepaired_apply {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (uCur : Fin N → ℝ) (ρa : ℝ) (v z : Fin N → ℝ) (n : Fin N) :
    admmLinearTermRepaired JP M uCur ρa v z n =
      gradLogDetCost JP M uCur n + ρa * (uCur n - v n + z n) := by
  rw [admmLinearTermRepaired]

/-- Closed-form `u`-update `uCur - Φ⁻¹ (d - ((1ᵀ Φ⁻¹ d) / (1ᵀ Φ⁻¹ 1)) 1)` with
`Φ = T + ρ_a I` (`main.tex:899`). -/
noncomputable def uUpdateClosedForm {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (ρa : ℝ)
    (uCur d : Fin N → ℝ) (n : Fin N) : ℝ :=
  let Φinv := (T + ρa • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹
  let ones : Fin N → ℝ := fun _ ↦ 1
  let ν := (ones ⬝ᵥ (Φinv *ᵥ d)) / (ones ⬝ᵥ (Φinv *ᵥ ones))
  uCur n - (Φinv *ᵥ (d - ν • ones)) n

lemma uUpdateClosedForm_def {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (ρa : ℝ)
    (uCur d : Fin N → ℝ) :
    uUpdateClosedForm T ρa uCur d =
      let Φinv := (T + ρa • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹
      let ones : Fin N → ℝ := fun _ ↦ 1
      let ν := (ones ⬝ᵥ (Φinv *ᵥ d)) / (ones ⬝ᵥ (Φinv *ᵥ ones))
      fun n ↦ uCur n - (Φinv *ᵥ (d - ν • ones)) n :=
  funext fun n ↦ by rw [uUpdateClosedForm]

@[simp]
lemma uUpdateClosedForm_apply {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (ρa : ℝ)
    (uCur d : Fin N → ℝ) (n : Fin N) :
    uUpdateClosedForm T ρa uCur d n =
      let Φinv := (T + ρa • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹
      let ones : Fin N → ℝ := fun _ ↦ 1
      let ν := (ones ⬝ᵥ (Φinv *ᵥ d)) / (ones ⬝ᵥ (Φinv *ᵥ ones))
      uCur n - (Φinv *ᵥ (d - ν • ones)) n := by
  rw [uUpdateClosedForm]

/-- Closed-form `v`-update obtained by projecting `-(ρ / ρ_a) d_γ + u_{m+1} + z_m` onto the box
`[0, 1]^N` (`main.tex:915-927`). -/
noncomputable def vUpdateClosedForm {N : ℕ} (ρ ρa γ : ℝ) (uCur uNext z : Fin N → ℝ)
    (n : Fin N) : ℝ :=
  let vTilde := -(ρ / ρa) * gradL0Approx γ uCur n + uNext n + z n
  max 0 (min 1 vTilde)

lemma vUpdateClosedForm_def {N : ℕ} (ρ ρa γ : ℝ) (uCur uNext z : Fin N → ℝ) :
    vUpdateClosedForm ρ ρa γ uCur uNext z =
      fun n ↦ max 0 (min 1 (-(ρ / ρa) * gradL0Approx γ uCur n + uNext n + z n)) :=
  funext fun n ↦ by rw [vUpdateClosedForm]

@[simp]
lemma vUpdateClosedForm_apply {N : ℕ} (ρ ρa γ : ℝ) (uCur uNext z : Fin N → ℝ) (n : Fin N) :
    vUpdateClosedForm ρ ρa γ uCur uNext z n =
      max 0 (min 1 (-(ρ / ρa) * gradL0Approx γ uCur n + uNext n + z n)) := by
  rw [vUpdateClosedForm]

/-- Coordinatewise identification of `vUpdateClosedForm` with `BoxProjection.waterFillVec` on
`[0, 1]^N` (`lam = 0`). -/
theorem vUpdateClosedForm_eq_waterFillVec {N : ℕ} (ρ ρa γ : ℝ) (uCur uNext z : Fin N → ℝ)
    (n : Fin N) :
    vUpdateClosedForm ρ ρa γ uCur uNext z n =
      BoxProjection.waterFillVec (fun _ ↦ 0) (fun _ ↦ 1)
        (WithLp.toLp 2 fun k ↦ -(ρ / ρa) * gradL0Approx γ uCur k + uNext k + z k) 0 n := by
  simp [vUpdateClosedForm_apply, BoxProjection.waterFillVec_apply]

/-- Scaled dual update `z_{m+1} = z_m + u_{m+1} - v_{m+1}` (`main.tex:869`). -/
def zUpdate {N : ℕ} (uNext vNext z : Fin N → ℝ) (n : Fin N) : ℝ :=
  z n + uNext n - vNext n

lemma zUpdate_def {N : ℕ} (uNext vNext z : Fin N → ℝ) :
    zUpdate uNext vNext z = fun n ↦ z n + uNext n - vNext n :=
  funext fun n ↦ by rw [zUpdate]

@[simp]
lemma zUpdate_apply {N : ℕ} (uNext vNext z : Fin N → ℝ) (n : Fin N) :
    zUpdate uNext vNext z n = z n + uNext n - vNext n := by rw [zUpdate]

/-- Exact optimality and uniqueness of `uUpdateClosedForm` with `admmLinearTermRepaired` for the
equality-constrained `u`-subproblem (`\label{subprobu}`, `main.tex:865-866, 899`). -/
theorem isMinOn_uUpdateClosedForm {N : ℕ} (hN : 1 ≤ N) (JP : Matrix d d ℝ)
    (M : Fin N → Matrix d d ℝ) {ρ γ : ℝ} {T : Matrix (Fin N) (Fin N) ℝ} (hT : T.PosDef)
    {ρa : ℝ} (hρa : 0 < ρa) {uCur : Fin N → ℝ} {Nmax : ℝ}
    (huCur : ∑ n : Fin N, uCur n = Nmax) (v z : Fin N → ℝ) :
    let dRep := admmLinearTermRepaired JP M uCur ρa v z
    let uStar := uUpdateClosedForm T ρa uCur dRep
    (∑ n : Fin N, uStar n = Nmax) ∧
      IsMinOn (fun u ↦ admmAugLag JP M ρ γ T uCur ρa u v z)
        {u : Fin N → ℝ | ∑ n : Fin N, u n = Nmax} uStar ∧
      ∀ u : Fin N → ℝ, ∑ n : Fin N, u n = Nmax → u ≠ uStar →
        admmAugLag JP M ρ γ T uCur ρa uStar v z < admmAugLag JP M ρ γ T uCur ρa u v z := by
  intro dRep uStar
  set Φ : Matrix (Fin N) (Fin N) ℝ := T + ρa • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hΦ : Φ.PosDef := hT.add (Matrix.PosDef.one.smul hρa)
  have hΦinv : Φ⁻¹.PosDef := hΦ.inv
  have hΦdet : IsUnit Φ.det := isUnit_iff_ne_zero.mpr hΦ.det_pos.ne'
  let ones : Fin N → ℝ := fun _ ↦ 1
  have hones_ne : ones ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, hN⟩; norm_num [ones] at h0
  have hdenom_pos : 0 < ones ⬝ᵥ (Φ⁻¹ *ᵥ ones) := by
    simpa using hΦinv.dotProduct_mulVec_pos hones_ne
  let ν : ℝ := (ones ⬝ᵥ (Φ⁻¹ *ᵥ dRep)) / (ones ⬝ᵥ (Φ⁻¹ *ᵥ ones))
  have huStar_sub : uStar - uCur = -(Φ⁻¹ *ᵥ (dRep - ν • ones)) := by
    ext n; simp [uStar, uUpdateClosedForm_def, Φ, ones, ν]
  have hsum_uStar : ∑ n : Fin N, uStar n = Nmax := by
    have hdot : ones ⬝ᵥ uStar = Nmax := by
      have hsplit : uStar = uCur - Φ⁻¹ *ᵥ (dRep - ν • ones) := by
        ext n; simp [uStar, uUpdateClosedForm_def, Φ, ones, ν]
      rw [hsplit, dotProduct_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      have h1 : ones ⬝ᵥ uCur = Nmax := by simpa [ones, dotProduct] using huCur
      have hν : ν * (ones ⬝ᵥ (Φ⁻¹ *ᵥ ones)) = ones ⬝ᵥ (Φ⁻¹ *ᵥ dRep) :=
        div_mul_cancel₀ _ hdenom_pos.ne'
      linarith
    simpa [ones, dotProduct] using hdot
  have hquad_diff : ∀ u : Fin N → ℝ, ∑ n : Fin N, u n = Nmax →
      admmAugLag JP M ρ γ T uCur ρa u v z - admmAugLag JP M ρ γ T uCur ρa uStar v z =
        (1 / 2 : ℝ) * ((u - uStar) ⬝ᵥ (Φ *ᵥ (u - uStar))) := by
    intro u hu
    let w : Fin N → ℝ := u - uCur
    let wStar : Fin N → ℝ := uStar - uCur
    let δ : Fin N → ℝ := u - uStar
    have hw_split : w = wStar + δ := by ext n; simp [w, wStar, δ]
    have hδ_sum : ones ⬝ᵥ δ = 0 := by
      have : ∑ n : Fin N, (u n - uStar n) = 0 := by
        rw [Finset.sum_sub_distrib, hu, hsum_uStar, sub_self]
      simpa [ones, dotProduct, δ] using this
    have hwStar_eq : Φ *ᵥ wStar = -(dRep - ν • ones) := by
      change Φ *ᵥ (uStar - uCur) = _
      rw [huStar_sub, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv Φ hΦdet, Matrix.one_mulVec]
    have hgrad_orth : (dRep + Φ *ᵥ wStar) ⬝ᵥ δ = 0 := by
      have hsum : dRep + Φ *ᵥ wStar = ν • ones := by rw [hwStar_eq]; module
      rw [hsum, smul_dotProduct, smul_eq_mul, hδ_sum, mul_zero]
    have haug_exp : ∀ x : Fin N → ℝ,
        admmAugLag JP M ρ γ T uCur ρa x v z =
          (logDetCost JP M uCur + ρ * l0ApproxSurr γ v uCur +
            (ρa / 2) * ∑ n : Fin N, (uCur n - v n + z n) ^ 2) +
            (dRep ⬝ᵥ (x - uCur) + (1 / 2 : ℝ) * ((x - uCur) ⬝ᵥ (Φ *ᵥ (x - uCur)))) := by
      intro x
      simp only [admmAugLag_def, quadLogDetSurr_def, dotProduct, dRep, admmLinearTermRepaired_apply,
        Φ, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.sub_apply]
      have hsum_eq :
          ∑ n : Fin N, (gradLogDetCost JP M uCur n + ρa * (uCur n - v n + z n)) *
              (x n - uCur n) +
            (1 / 2 : ℝ) * ∑ n : Fin N, (x n - uCur n) *
              ((T *ᵥ (x - uCur)) n + ρa * (x n - uCur n)) +
            (ρa / 2) * ∑ n : Fin N, (uCur n - v n + z n) ^ 2 =
          ∑ n : Fin N, gradLogDetCost JP M uCur n * (x n - uCur n) +
            (1 / 2 : ℝ) * ∑ n : Fin N, (x n - uCur n) * (T *ᵥ (x - uCur)) n +
            (ρa / 2) * ∑ n : Fin N, (x n - v n + z n) ^ 2 := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun n _ ↦ by ring
      linarith [hsum_eq]
    rw [haug_exp u, haug_exp uStar, add_sub_add_left_eq_sub]
    change (dRep ⬝ᵥ w + (1 / 2 : ℝ) * (w ⬝ᵥ (Φ *ᵥ w))) -
        (dRep ⬝ᵥ wStar + (1 / 2 : ℝ) * (wStar ⬝ᵥ (Φ *ᵥ wStar))) =
      (1 / 2 : ℝ) * (δ ⬝ᵥ (Φ *ᵥ δ))
    have hΦsymm : Φᵀ = Φ := hΦ.isHermitian.isSymm.eq
    have hcross : wStar ⬝ᵥ (Φ *ᵥ δ) = δ ⬝ᵥ (Φ *ᵥ wStar) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hΦsymm, dotProduct_comm]
    have hgrad_orth' : dRep ⬝ᵥ δ + δ ⬝ᵥ (Φ *ᵥ wStar) = 0 := by
      simpa only [add_dotProduct, dotProduct_comm (Φ *ᵥ wStar) δ] using hgrad_orth
    rw [hw_split, dotProduct_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
      add_dotProduct, hcross]
    linarith [hgrad_orth']
  refine ⟨hsum_uStar, fun u hu ↦ ?_, fun u hu hne ↦ ?_⟩
  · change admmAugLag JP M ρ γ T uCur ρa uStar v z ≤ admmAugLag JP M ρ γ T uCur ρa u v z
    have hdiff := hquad_diff u hu
    have hnn : 0 ≤ (u - uStar) ⬝ᵥ (Φ *ᵥ (u - uStar)) := by
      simpa using hΦ.posSemidef.dotProduct_mulVec_nonneg (u - uStar)
    linarith
  · have hdiff := hquad_diff u hu
    have hpos : 0 < (u - uStar) ⬝ᵥ (Φ *ᵥ (u - uStar)) := by
      simpa using hΦ.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    linarith

/-- **Erratum 2 (`main.tex:887`)**: using the paper's literal `admmLinearTermPaper`
(`d_u - ρ_a (v - z)`) in `uUpdateClosedForm` fails to solve `\label{subprobu}`. On `d = Fin 1`,
`N = 2`, `Nmax = 1`, `JP = 1`, `M₀ = M₁ = 1`, `T = 1`, `ρ = γ = ρ_a = 1`, `uCur = ![1, 0]`,
`v = ![1, 0]`, `z = 0`, the literal formula yields `u_paper = ![5 / 4, -1 / 4]`, which leaves
`[0, 1]^2` and strictly increases `admmAugLag` above the true minimizer `u_rep = ![1, 0]`. -/
theorem admmLinearTermPaper_not_isMinOn :
    let JP : Matrix (Fin 1) (Fin 1) ℝ := 1
    let M : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let T : Matrix (Fin 2) (Fin 2) ℝ := 1
    let uCur : Fin 2 → ℝ := fun n ↦ if n = 0 then 1 else 0
    let v : Fin 2 → ℝ := uCur
    let z : Fin 2 → ℝ := 0
    let uPaper := uUpdateClosedForm T 1 uCur (admmLinearTermPaper JP M uCur 1 v z)
    uPaper 0 = 5 / 4 ∧ uPaper 1 = -1 / 4 ∧
      ¬ IsMinOn (fun u ↦ admmAugLag JP M 1 1 T uCur 1 u v z)
        {u : Fin 2 → ℝ | ∑ n : Fin 2, u n = 1} uPaper := by
  intro JP M T uCur v z uPaper
  have hJinv : (JP + ∑ k : Fin 2, uCur k • M k)⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hJ : JP + ∑ k : Fin 2, uCur k • M k = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; simp [JP, M, uCur]; ring
    rw [hJ]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hΦinv : (T + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hΦ : T + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by ext i j; simp [T]; ring
    rw [hΦ]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hgrad : ∀ n : Fin 2, gradLogDetCost JP M uCur n = -1 / 2 := fun n ↦ by
    rw [gradLogDetCost_apply, hJinv]; simp [M, Matrix.trace, Matrix.diag_apply]; norm_num
  have hp0 : uPaper 0 = 5 / 4 := by
    dsimp only [uPaper]
    rw [uUpdateClosedForm_apply]
    simp only [hΦinv, admmLinearTermPaper_apply, hgrad, v, z, Pi.zero_apply, sub_zero, dotProduct,
      Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_two, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, uCur]
    norm_num
  have hp1 : uPaper 1 = -1 / 4 := by
    dsimp only [uPaper]
    rw [uUpdateClosedForm_apply]
    simp only [hΦinv, admmLinearTermPaper_apply, hgrad, v, z, Pi.zero_apply, sub_zero, dotProduct,
      Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_two, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, uCur]
    norm_num
  refine ⟨hp0, hp1, fun hmin ↦ ?_⟩
  have hmin_rep := isMinOn_uUpdateClosedForm (N := 2) (by norm_num) JP M
    (ρ := 1) (γ := 1) (T := T) Matrix.PosDef.one (ρa := 1) (by norm_num)
    (by simp [uCur] : ∑ n : Fin 2, uCur n = 1) v z
  have hpaper_mem : ∑ n : Fin 2, uPaper n = 1 := by rw [Fin.sum_univ_two, hp0, hp1]; norm_num
  have hne : uPaper ≠
      uUpdateClosedForm T 1 uCur (admmLinearTermRepaired JP M uCur 1 v z) := fun heq ↦ by
    have hrep0 : uUpdateClosedForm T 1 uCur (admmLinearTermRepaired JP M uCur 1 v z) 0 = 1 := by
      rw [uUpdateClosedForm_apply]
      simp only [hΦinv, admmLinearTermRepaired_apply, hgrad, v, z, Pi.zero_apply, add_zero,
        dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_two,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, uCur]
      norm_num
    linarith [hp0, hrep0, congrFun heq 0]
  have hlt := hmin_rep.2.2 uPaper hpaper_mem hne
  exact hlt.not_ge (hmin hmin_rep.1)

/-- Exact optimality and uniqueness of `vUpdateClosedForm` for the box-constrained
`v`-subproblem (`\label{subprobv}`, `main.tex:867-868, 915-927`). -/
theorem isMinOn_vUpdateClosedForm {N : ℕ} (JP : Matrix d d ℝ) (M : Fin N → Matrix d d ℝ)
    (ρ γ : ℝ) (T : Matrix (Fin N) (Fin N) ℝ) (uCur : Fin N → ℝ) {ρa : ℝ} (hρa : 0 < ρa)
    (uNext z : Fin N → ℝ) :
    let vStar := vUpdateClosedForm ρ ρa γ uCur uNext z
    (∀ n, 0 ≤ vStar n ∧ vStar n ≤ 1) ∧
      IsMinOn (fun v ↦ admmAugLag JP M ρ γ T uCur ρa uNext v z)
        {v : Fin N → ℝ | ∀ n, 0 ≤ v n ∧ v n ≤ 1} vStar ∧
      ∀ v : Fin N → ℝ, (∀ n, 0 ≤ v n ∧ v n ≤ 1) → v ≠ vStar →
        admmAugLag JP M ρ γ T uCur ρa uNext vStar z <
          admmAugLag JP M ρ γ T uCur ρa uNext v z := by
  intro vStar
  have hv_box : ∀ n, 0 ≤ vStar n ∧ vStar n ≤ 1 := fun n ↦ by
    simp only [vStar, vUpdateClosedForm_apply]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hdiff_ge : ∀ v : Fin N → ℝ, (∀ n, 0 ≤ v n ∧ v n ≤ 1) →
      (ρa / 2) * ∑ n : Fin N, (v n - vStar n) ^ 2 ≤
        admmAugLag JP M ρ γ T uCur ρa uNext v z -
          admmAugLag JP M ρ γ T uCur ρa uNext vStar z := by
    intro v hv
    let vTilde : Fin N → ℝ := fun n ↦ -(ρ / ρa) * gradL0Approx γ uCur n + uNext n + z n
    have hcoord : ∀ n : Fin N,
        (v n - vStar n) ^ 2 ≤ (v n - vTilde n) ^ 2 - (vStar n - vTilde n) ^ 2 := by
      intro n
      have hclamp : vStar n = max 0 (min 1 (vTilde n)) := rfl
      have horth : 0 ≤ (vStar n - vTilde n) * (v n - vStar n) := by
        rcases le_or_gt (vTilde n) 0 with hle0 | hgt0
        · have hv0 : vStar n = 0 := by rw [hclamp]; exact max_eq_left (min_le_of_right_le hle0)
          rw [hv0, zero_sub, sub_zero]
          exact mul_nonneg (neg_nonneg.mpr hle0) (hv n).1
        · rcases le_or_gt (vTilde n) 1 with hle1 | hgt1
          · have hve : vStar n = vTilde n := by
              rw [hclamp, min_eq_right hle1, max_eq_right hgt0.le]
            rw [hve, sub_self, zero_mul]
          · have hv1 : vStar n = 1 := by
              rw [hclamp, min_eq_left hgt1.le, max_eq_right zero_le_one]
            rw [hv1]
            exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hgt1.le) (sub_nonpos.mpr (hv n).2)
      nlinarith
    have hρ_eq : ρ = ρa * (ρ / ρa) := (mul_div_cancel₀ ρ hρa.ne').symm
    have haug_sub :
        admmAugLag JP M ρ γ T uCur ρa uNext v z -
          admmAugLag JP M ρ γ T uCur ρa uNext vStar z =
          (ρa / 2) * ∑ n : Fin N, ((v n - vTilde n) ^ 2 - (vStar n - vTilde n) ^ 2) := by
      simp only [admmAugLag_def, l0ApproxSurr_def, dotProduct, Pi.sub_apply]
      have hρ_sum :
          (ρ * (l0Approx γ uCur + ∑ n : Fin N, gradL0Approx γ uCur n * (v n - uCur n)) +
              (ρa / 2) * ∑ n : Fin N, (uNext n - v n + z n) ^ 2) -
            (ρ * (l0Approx γ uCur + ∑ n : Fin N, gradL0Approx γ uCur n * (vStar n - uCur n)) +
              (ρa / 2) * ∑ n : Fin N, (uNext n - vStar n + z n) ^ 2) =
            (ρa / 2) * ∑ n : Fin N, ((v n - vTilde n) ^ 2 - (vStar n - vTilde n) ^ 2) := by
        rw [hρ_eq]
        have hlhs :
            (ρa * (ρ / ρa) *
                  (l0Approx γ uCur + ∑ n : Fin N, gradL0Approx γ uCur n * (v n - uCur n)) +
                (ρa / 2) * ∑ n : Fin N, (uNext n - v n + z n) ^ 2) -
              (ρa * (ρ / ρa) *
                  (l0Approx γ uCur + ∑ n : Fin N, gradL0Approx γ uCur n * (vStar n - uCur n)) +
                (ρa / 2) * ∑ n : Fin N, (uNext n - vStar n + z n) ^ 2) =
              ∑ n : Fin N,
                (ρa * (ρ / ρa) * gradL0Approx γ uCur n * (v n - vStar n) +
                  (ρa / 2) * ((uNext n - v n + z n) ^ 2 - (uNext n - vStar n + z n) ^ 2)) := by
          simp only [mul_add, Finset.mul_sum]
          rw [add_assoc, add_assoc, add_sub_add_left_eq_sub, add_sub_add_comm,
            ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun n _ ↦ by ring
        rw [hlhs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [vTilde]; ring
      linarith [hρ_sum]
    rw [haug_sub]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hcoord n) (by positivity)
  refine ⟨hv_box, fun v hv ↦ ?_, fun v hv hne ↦ ?_⟩
  · change admmAugLag JP M ρ γ T uCur ρa uNext vStar z ≤
      admmAugLag JP M ρ γ T uCur ρa uNext v z
    have h1 := hdiff_ge v hv
    have h2 : 0 ≤ (ρa / 2) * ∑ n : Fin N, (v n - vStar n) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ sq_nonneg _)
    linarith
  · have h1 := hdiff_ge v hv
    obtain ⟨n₀, hn₀⟩ : ∃ n₀ : Fin N, v n₀ ≠ vStar n₀ := by
      by_contra h
      push Not at h
      exact hne (funext h)
    have hsq_pos : 0 < (v n₀ - vStar n₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn₀)
    have hsum_pos : 0 < ∑ n : Fin N, (v n - vStar n) ^ 2 :=
      lt_of_lt_of_le hsq_pos (Finset.single_le_sum (fun n _ ↦ sq_nonneg (v n - vStar n))
        (Finset.mem_univ n₀))
    have hpos : 0 < (ρa / 2) * ∑ n : Fin N, (v n - vStar n) ^ 2 :=
      mul_pos (by positivity) hsum_pos
    linarith

/-- **Remark 2 (`main.tex:1040-1055`)**: when `T = CT • 1` with `CT + ρa ≠ 0`,
the closed-form ADMM `u`-update simplifies to the scaled projected gradient step
`uCur - (CT + ρa)⁻¹ • (d - ((∑ k, d k) / N) • 1)`. -/
theorem uUpdateClosedForm_diagonal_eq {N : ℕ} (CT ρa : ℝ) (hstep : CT + ρa ≠ 0)
    (uCur d : Fin N → ℝ) (n : Fin N) :
    uUpdateClosedForm (CT • (1 : Matrix (Fin N) (Fin N) ℝ)) ρa uCur d n =
      uCur n - (CT + ρa)⁻¹ * (d n - (∑ k : Fin N, d k) / (N : ℝ)) := by
  have hΦ : CT • (1 : Matrix (Fin N) (Fin N) ℝ) + ρa • (1 : Matrix (Fin N) (Fin N) ℝ) =
      (CT + ρa) • (1 : Matrix (Fin N) (Fin N) ℝ) := by rw [← add_smul]
  have hΦinv : (CT • (1 : Matrix (Fin N) (Fin N) ℝ) + ρa • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ =
      (CT + ρa)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    rw [hΦ]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hstep, one_smul, mul_one]
  let ones : Fin N → ℝ := fun _ ↦ 1
  have hones_d : ones ⬝ᵥ (((CT + ρa)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ d) =
      (CT + ρa)⁻¹ * ∑ k : Fin N, d k := by
    simp [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Finset.mul_sum, ones]
  have hones_1 : ones ⬝ᵥ (((CT + ρa)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ ones) =
      (CT + ρa)⁻¹ * (N : ℝ) := by
    simp [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, ones, mul_comm]
  have hν : (ones ⬝ᵥ (((CT + ρa)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ d)) /
        (ones ⬝ᵥ (((CT + ρa)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ ones)) =
      (∑ k : Fin N, d k) / (N : ℝ) := by
    rw [hones_d, hones_1, mul_div_mul_left _ _ (inv_ne_zero hstep)]
  rw [uUpdateClosedForm_apply]
  dsimp only
  rw [hΦinv]
  have hν' : ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ
        (((CT + ρa)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ d)) /
      ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ
        (((CT + ρa)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ (fun _ : Fin N ↦ (1 : ℝ)))) =
      (∑ k : Fin N, d k) / (N : ℝ) := hν
  rw [hν', Matrix.smul_mulVec, Matrix.one_mulVec]
  simp

private lemma remark1_setup
    (M : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (hM0 : M 0 = Matrix.diagonal fun i ↦ if i = (0, 0) then (2 : ℝ) else 0)
    (hM1 : M 1 = Matrix.diagonal fun i ↦ if i = (0, 0) then (0 : ℝ) else 2) :
    let uCur : Fin 2 → ℝ := fun _ ↦ 1 / 2
    (∀ n, (M n).PosSemidef) ∧ uCur ∈ snSimplexSet 2 1 ∧
      gradLogDetCost (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) M uCur 0 = -1 ∧
      gradLogDetCost (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) M uCur 1 = -3 := by
  intro uCur
  have hM : ∀ n, (M n).PosSemidef := fun n ↦ by
    fin_cases n
    · dsimp; rw [hM0, Matrix.posSemidef_diagonal_iff]; intro i; split_ifs <;> norm_num
    · dsimp; rw [hM1, Matrix.posSemidef_diagonal_iff]; intro i; split_ifs <;> norm_num
  have huCur : uCur ∈ snSimplexSet 2 1 :=
    mem_snSimplexSet_iff.mpr ⟨by simp [uCur], fun _ ↦ by constructor <;> norm_num [uCur]⟩
  have hJinv : ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) + ∑ k : Fin 2, uCur k • M k)⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
    have hJ : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) + ∑ k : Fin 2, uCur k • M k =
        (2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
      ext i j
      simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, uCur,
        hM0, hM1]
      fin_cases i <;> fin_cases j <;> simp [Prod.mk.injEq] <;> norm_num
    rw [hJ]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fintype.sum_prod_type]
  have hg0 : gradLogDetCost (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) M uCur 0 = -1 := by
    rw [gradLogDetCost_apply, hJinv, hM0]
    simp [Matrix.trace, Matrix.diag_apply]
  have hg1 : gradLogDetCost (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) M uCur 1 = -3 := by
    rw [gradLogDetCost_apply, hJinv, hM1]
    simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Prod.mk.injEq]
    norm_num
  exact ⟨hM, huCur, hg0, hg1⟩

/-- **Erratum 3a (Remark 1, `main.tex:966-968, 1143`)**: even with the repaired ADMM linear term
`admmLinearTermRepaired`, neither `admmAugLag` nor `mmSurrogate` is monotone non-increasing over
ADMM iterations. On `d = Fin 2 × Fin 2`, `N = 2`, `Nmax = 1`, `JP = 1`, `M₀ = diag(2,0,0,0)`,
`M₁ = diag(0,2,2,2)`, `uCur = ![1/2, 1/2]`, `T = 1`, `ρ_a = 1`, `ρ = exp 1 / 2`, `γ = 2`:
`admmAugLag` increases at `m = 0 → 1` (`0 < 1/4` above anchor cost) and `mmSurrogate` increases
at `m = 1 → 2` (`-3/4 < -7/16` relative to anchor cost). -/
theorem remark1_admm_cost_increases_repaired :
    let JP : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    let M : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fun n ↦ if n = 0
      then Matrix.diagonal fun i ↦ if i = (0, 0) then 2 else 0
      else Matrix.diagonal fun i ↦ if i = (0, 0) then 0 else 2
    let uCur : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let T : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ρa : ℝ := 1
    let ρ : ℝ := Real.exp 1 / 2
    let γ : ℝ := 2
    let u₀ : Fin 2 → ℝ := uCur
    let v₀ : Fin 2 → ℝ := uCur
    let z₀ : Fin 2 → ℝ := 0
    let u₁ := uUpdateClosedForm T ρa uCur (admmLinearTermRepaired JP M uCur ρa v₀ z₀)
    let v₁ := vUpdateClosedForm ρ ρa γ uCur u₁ z₀
    let z₁ := zUpdate u₁ v₁ z₀
    let u₂ := uUpdateClosedForm T ρa uCur (admmLinearTermRepaired JP M uCur ρa v₁ z₁)
    JP.PosDef ∧ (∀ n, (M n).PosSemidef) ∧ T.PosDef ∧ uCur ∈ snSimplexSet 2 1 ∧
      admmAugLag JP M ρ γ T uCur ρa u₀ v₀ z₀ < admmAugLag JP M ρ γ T uCur ρa u₁ v₁ z₁ ∧
      mmSurrogate JP M ρ γ T u₁ uCur < mmSurrogate JP M ρ γ T u₂ uCur := by
  intro JP M uCur T ρa ρ γ u₀ v₀ z₀ u₁ v₁ z₁ u₂
  obtain ⟨hM, huCur, hg0, hg1⟩ := remark1_setup M (by simp [M]) (by simp [M])
  have huUp : ∀ (d : Fin 2 → ℝ) (n : Fin 2),
      uUpdateClosedForm T ρa uCur d n = uCur n - (1 / 2 : ℝ) * (d n - (d 0 + d 1) / 2) := by
    intro d n
    have h := uUpdateClosedForm_diagonal_eq (N := 2) 1 1 (by norm_num) uCur d n
    rw [one_smul, show (1 + 1 : ℝ)⁻¹ = 1 / 2 by norm_num] at h
    simpa [T, ρa, Fin.sum_univ_two] using h
  have hρg : ∀ n : Fin 2, ρ * gradL0Approx γ uCur n = 1 := fun n ↦ by
    simp only [ρ, γ, gradL0Approx_apply, uCur]
    rw [show -2 * (1 / 2 : ℝ) = -1 by norm_num]
    calc Real.exp 1 / 2 * (2 * Real.exp (-1)) = Real.exp 1 * Real.exp (-1) := by ring
      _ = Real.exp (1 + (-1)) := (Real.exp_add 1 (-1)).symm
      _ = 1 := by simp
  have hu₁ : u₁ = fun n : Fin 2 ↦ if n = 0 then 0 else 1 := by
    suffices h : ∀ n : Fin 2, u₁ n = if n = 0 then 0 else 1 from funext h
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;>
      · simp only [u₁, huUp, admmLinearTermRepaired_apply, v₀, z₀, uCur, JP, ρa, Pi.zero_apply]
        rw [hg0, hg1]; norm_num
  have hv₁ : v₁ = 0 := by
    suffices h : ∀ n : Fin 2, v₁ n = 0 from funext h
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;>
      · simp only [v₁, vUpdateClosedForm_apply, hu₁, z₀, ρa, Pi.zero_apply, div_one, neg_mul, hρg]
        norm_num
  have hz₁ : z₁ = fun n : Fin 2 ↦ if n = 0 then 0 else 1 := by
    ext n; fin_cases n <;> simp [z₁, zUpdate_apply, hu₁, hv₁, z₀]
  have hu₂ : u₂ = fun n : Fin 2 ↦ if n = 0 then 1 / 4 else 3 / 4 := by
    suffices h : ∀ n : Fin 2, u₂ n = if n = 0 then 1 / 4 else 3 / 4 from funext h
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;>
      · simp only [u₂, huUp, admmLinearTermRepaired_apply, hv₁, hz₁, uCur, JP, ρa, Pi.zero_apply]
        rw [hg0, hg1]; norm_num
  have hlag0 : admmAugLag JP M ρ γ T uCur ρa u₀ v₀ z₀ =
      logDetCost JP M uCur + ρ * l0Approx γ uCur := by
    simp [admmAugLag_def, quadLogDetSurr_def, l0ApproxSurr_def, u₀, v₀, z₀, uCur]
  have hq1 : quadLogDetSurr JP M T u₁ uCur = logDetCost JP M uCur - 3 / 4 := by
    rw [quadLogDetSurr_def]
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, JP, hu₁, uCur, T,
      Matrix.mulVec, Matrix.one_apply]
    rw [hg0, hg1]; norm_num; ring
  have hlag1 : admmAugLag JP M ρ γ T uCur ρa u₁ v₁ z₁ =
      logDetCost JP M uCur + ρ * l0Approx γ uCur + 1 / 4 := by
    have hl : ρ * l0ApproxSurr γ v₁ uCur = ρ * l0Approx γ uCur - 1 := by
      rw [l0ApproxSurr_def, mul_add]
      have hdot : ρ * (gradL0Approx γ uCur ⬝ᵥ (v₁ - uCur)) = -1 := by
        rw [dotProduct, Finset.mul_sum, Fin.sum_univ_two]
        simp only [Pi.sub_apply, hv₁, Pi.zero_apply, zero_sub, uCur, mul_neg, ← mul_assoc, hρg]
        norm_num
      linarith
    have hpen : (ρa / 2) * ∑ n : Fin 2, (u₁ n - v₁ n + z₁ n) ^ 2 = 2 := by
      simp [Fin.sum_univ_two, hu₁, hv₁, hz₁, ρa]; norm_num
    rw [admmAugLag_def, hq1, hl, hpen]; ring
  have hsurr1 : mmSurrogate JP M ρ γ T u₁ uCur =
      logDetCost JP M uCur + ρ * l0Approx γ uCur - 3 / 4 := by
    rw [mmSurrogate_def]
    have hl : ρ * l0ApproxSurr γ u₁ uCur = ρ * l0Approx γ uCur := by
      rw [l0ApproxSurr_def, mul_add]
      have hdot : ρ * (gradL0Approx γ uCur ⬝ᵥ (u₁ - uCur)) = 0 := by
        rw [dotProduct, Finset.mul_sum, Fin.sum_univ_two]
        simp only [Pi.sub_apply, hu₁, uCur, ← mul_assoc, hρg]
        norm_num
      linarith
    linarith
  have hsurr2 : mmSurrogate JP M ρ γ T u₂ uCur =
      logDetCost JP M uCur + ρ * l0Approx γ uCur - 7 / 16 := by
    rw [mmSurrogate_def]
    have hq2 : quadLogDetSurr JP M T u₂ uCur = logDetCost JP M uCur - 7 / 16 := by
      rw [quadLogDetSurr_def]
      simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, JP, hu₂, uCur, T,
        Matrix.mulVec, Matrix.one_apply]
      rw [hg0, hg1]; norm_num; ring
    have hl : ρ * l0ApproxSurr γ u₂ uCur = ρ * l0Approx γ uCur := by
      rw [l0ApproxSurr_def, mul_add]
      have hdot : ρ * (gradL0Approx γ uCur ⬝ᵥ (u₂ - uCur)) = 0 := by
        rw [dotProduct, Finset.mul_sum, Fin.sum_univ_two]
        simp only [Pi.sub_apply, hu₂, uCur, ← mul_assoc, hρg]
        norm_num
      linarith
    linarith
  exact ⟨Matrix.PosDef.one, hM, Matrix.PosDef.one, huCur, by linarith, by linarith⟩

/-- **Erratum 3b (Remark 1, `main.tex:966-968, 1143`)**: with the paper's literal linear term
`admmLinearTermPaper` (`L887`) and `ρ = 0`, `admmAugLag` strictly increases from `m = 1` to
`m = 2` (`-3 / 4 < -11 / 16` relative to `logDetCost JP M uCur`). -/
theorem remark1_admm_augLag_increases_paper :
    let JP : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    let M : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fun n ↦ if n = 0
      then Matrix.diagonal fun i ↦ if i = (0, 0) then 2 else 0
      else Matrix.diagonal fun i ↦ if i = (0, 0) then 0 else 2
    let uCur : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let T : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ρa : ℝ := 1
    let γ : ℝ := 2
    let v₀ : Fin 2 → ℝ := uCur
    let z₀ : Fin 2 → ℝ := 0
    let u₁ := uUpdateClosedForm T ρa uCur (admmLinearTermPaper JP M uCur ρa v₀ z₀)
    let v₁ := vUpdateClosedForm 0 ρa γ uCur u₁ z₀
    let z₁ := zUpdate u₁ v₁ z₀
    let u₂ := uUpdateClosedForm T ρa uCur (admmLinearTermPaper JP M uCur ρa v₁ z₁)
    let v₂ := vUpdateClosedForm 0 ρa γ uCur u₂ z₁
    let z₂ := zUpdate u₂ v₂ z₁
    admmAugLag JP M 0 γ T uCur ρa u₁ v₁ z₁ = logDetCost JP M uCur - 3 / 4 ∧
      admmAugLag JP M 0 γ T uCur ρa u₂ v₂ z₂ = logDetCost JP M uCur - 11 / 16 ∧
      admmAugLag JP M 0 γ T uCur ρa u₁ v₁ z₁ < admmAugLag JP M 0 γ T uCur ρa u₂ v₂ z₂ := by
  intro JP M uCur T ρa γ v₀ z₀ u₁ v₁ z₁ u₂ v₂ z₂
  obtain ⟨_, _, hg0, hg1⟩ := remark1_setup M (by simp [M]) (by simp [M])
  have huUp : ∀ (d : Fin 2 → ℝ) (n : Fin 2),
      uUpdateClosedForm T ρa uCur d n = uCur n - (1 / 2 : ℝ) * (d n - (d 0 + d 1) / 2) := by
    intro d n
    have h := uUpdateClosedForm_diagonal_eq (N := 2) 1 1 (by norm_num) uCur d n
    rw [one_smul, show (1 + 1 : ℝ)⁻¹ = 1 / 2 by norm_num] at h
    simpa [T, ρa, Fin.sum_univ_two] using h
  have hu₁ : u₁ = fun n : Fin 2 ↦ if n = 0 then 0 else 1 := by
    suffices h : ∀ n : Fin 2, u₁ n = if n = 0 then 0 else 1 from funext h
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;>
      · simp only [u₁, huUp, admmLinearTermPaper_apply, v₀, z₀, uCur, JP, ρa, Pi.zero_apply]
        rw [hg0, hg1]; norm_num
  have hv₁ : v₁ = fun n : Fin 2 ↦ if n = 0 then 0 else 1 := by
    ext n; fin_cases n <;> simp [v₁, vUpdateClosedForm_apply, hu₁, z₀]
  have hz₁ : z₁ = 0 := by ext n; fin_cases n <;> simp [z₁, zUpdate_apply, hu₁, hv₁, z₀]
  have hu₂ : u₂ = fun n : Fin 2 ↦ if n = 0 then -1 / 4 else 5 / 4 := by
    suffices h : ∀ n : Fin 2, u₂ n = if n = 0 then -1 / 4 else 5 / 4 from funext h
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;>
      · simp only [u₂, huUp, admmLinearTermPaper_apply, hv₁, hz₁, uCur, JP, ρa, Pi.zero_apply]
        rw [hg0, hg1]; norm_num
  have hv₂ : v₂ = fun n : Fin 2 ↦ if n = 0 then 0 else 1 := by
    suffices h : ∀ n : Fin 2, v₂ n = if n = 0 then 0 else 1 from funext h
    rw [Fin.forall_fin_two]
    exact ⟨by simp [v₂, vUpdateClosedForm_apply, hu₂, hz₁]; norm_num,
      by simp [v₂, vUpdateClosedForm_apply, hu₂, hz₁, min_eq_left (by norm_num : (1 : ℝ) ≤ 5 / 4)]⟩
  have hz₂ : z₂ = fun n : Fin 2 ↦ if n = 0 then -1 / 4 else 1 / 4 := by
    ext n; fin_cases n <;> simp [z₂, zUpdate_apply, hu₂, hv₂, hz₁]; norm_num
  have hlag1 : admmAugLag JP M 0 γ T uCur ρa u₁ v₁ z₁ = logDetCost JP M uCur - 3 / 4 := by
    rw [admmAugLag_def, quadLogDetSurr_def]
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, JP, hu₁, hv₁, hz₁, uCur, T, ρa,
      Matrix.mulVec, Matrix.one_apply, zero_mul, add_zero]
    rw [hg0, hg1]; norm_num; ring
  have hlag2 : admmAugLag JP M 0 γ T uCur ρa u₂ v₂ z₂ = logDetCost JP M uCur - 11 / 16 := by
    rw [admmAugLag_def, quadLogDetSurr_def]
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, JP, hu₂, hv₂, hz₂, uCur, T, ρa,
      Matrix.mulVec, Matrix.one_apply, zero_mul, add_zero]
    rw [hg0, hg1]; norm_num; ring
  exact ⟨hlag1, hlag2, by linarith⟩

end ADMMUpdates

end Papers.arxiv_2307_04977
