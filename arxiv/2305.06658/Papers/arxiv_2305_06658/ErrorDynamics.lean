module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luke S. Baker, Sachin Shivakumar, Dieter Armbruster, Rodrigo B. Platte, and Anatoly Zlotnik,
"Linear System Analysis and Optimal Control of Natural Gas Dynamics in Pipeline Networks",
arXiv:2305.06658 (v6), https://arxiv.org/abs/2305.06658. Original paper copyright
(c) 2023-2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2305_06658/README.md. -/

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_06658.Defs

import PaperLib.Probability.MarkovProcess.MatrixUniformization
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Duhamel Error Dynamics and Mean-Value-Theorem Intermediate State Matrices

This module formalizes the variation-of-constants (Duhamel) integral representation, $L^\infty$
operator-norm exponential decay for Hurwitz-stable matrices, and the Mean-Value-Theorem
intermediate Jacobian representation of Section 7 (`\section{Error Analysis}`) of Baker,
Shivakumar, Armbruster, Platte, and Zlotnik, *Linear System Analysis and Optimal Control of
Natural Gas Dynamics in Pipeline Networks* (`arXiv:2305.06658v6`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `GasNetwork.duhamel_integral_eq`, `GasNetwork.norm_duhamel_le`,
  `GasNetwork.exists_linfty_opNorm_exp_decay_of_isHurwitzStable`,
  `GasNetwork.integrableOn_linfty_opNorm_exp_of_isHurwitzStable`,
  `GasNetwork.tendsto_integral_linfty_opNorm_exp_of_isHurwitzStable`: Duhamel variation-of-constants
  formula and $L^\infty$ operator-norm exponential decay for Hurwitz-stable matrices.
* `GasNetwork.stateError`, `GasNetwork.norm_stateError`, `GasNetwork.edgeAlphaStar`,
  `GasNetwork.edgeBetaStar`, `GasNetwork.stateMatrixStar`,
  `GasNetwork.stateMatrixStar_sub_stateMatrix`, `GasNetwork.stateErrorRemainder`,
  `GasNetwork.nonlinearStateRhs_sub_linearStateRhs`, `GasNetwork.continuousOn_stateErrorRemainder`,
  `GasNetwork.exists_mvt_stateMatrix_representation`: Mean-Value-Theorem intermediate Jacobian
  matrices $A^*$, exact error dynamics $\dot{\bm{e}} = \overline{A}\bm{e} +
  (A^* - \overline{A})[\bm{\rho} - \overline{\bm{\rho}}; \varphi - \overline{\varphi}]$, and
  continuity of the nonlinear-minus-linear forcing residual.

## Source correspondence

* Section 7 (`sec:error`), `\eqref{eq:state_matrix_A2}`, `\eqref{eq:mean_value_dynamics}`,
  `\eqref{eq:state_matrix_A_star}`, `\eqref{eq:error_dynamics}`,
  `\eqref{eq:state_matrix_difference}`, `\eqref{eq:tight_error_bound}`:
  `GasNetwork.stateError`, `GasNetwork.edgeAlphaStar`, `GasNetwork.edgeBetaStar`,
  `GasNetwork.stateMatrixStar`, `GasNetwork.exists_mvt_stateMatrix_representation`,
  `GasNetwork.duhamel_integral_eq`, `GasNetwork.norm_duhamel_le`.
-/

public section

namespace Papers.arxiv_2305_06658

open Filter MeasureTheory
open scoped Matrix Topology

namespace GasNetwork

/-! ### Part 1: Operator-Norm Matrix Exponential Bounds and Duhamel Formula -/

section MatrixExponentialDuhamel

private lemma linfty_opNorm_le_of_mulVec_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ v : n → ℝ, ‖A *ᵥ v‖ ≤ C * ‖v‖) :
    (open scoped Matrix.Norms.Operator in ‖A‖) ≤ C := by
  open scoped Matrix.Norms.Operator in
  rw [Matrix.linfty_opNorm_eq_opNorm]
  exact ContinuousLinearMap.opNorm_le_bound _ hC h

private lemma continuousOn_finsetSum {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {ι : Type*} (s : Finset ι)
    {f : ι → α → β} {t : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_exp_sub_smul_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (t : ℝ) {e : ℝ → ι → ℝ} {e' : ι → ℝ} {τ : ℝ}
    (he : HasDerivAt e e' τ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • A) *ᵥ e u)
      (NormedSpace.exp ((t - τ) • A) *ᵥ (e' - A *ᵥ e τ)) τ := by
  have hsub : HasDerivAt (fun u : ℝ ↦ t - u) (-1) τ := by
    refine ((hasDerivAt_const τ t).sub (hasDerivAt_id τ)).congr_deriv ?_
    norm_num
  have hexp0 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
      (NormedSpace.exp ((t - τ) • A) * A) (t - τ) :=
    Matrix.hasDerivAt_exp_smul A (t - τ)
  have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • A))
      (-(NormedSpace.exp ((t - τ) • A) * A)) τ := by
    open scoped Matrix.Norms.Operator in
    refine (hexp0.scomp τ hsub).congr_deriv ?_
    simp
  refine hasDerivAt_pi.2 fun i ↦ ?_
  have hsum := HasDerivAt.sum fun (j : ι) (_ : j ∈ Finset.univ) ↦
    ((hasDerivAt_pi.1 (hasDerivAt_pi.1 hexp i) j).mul (hasDerivAt_pi.1 he j))
  have hfun : (fun u : ℝ ↦ (NormedSpace.exp ((t - u) • A) *ᵥ e u) i) =
      ∑ j : ι, (fun u : ℝ ↦ NormedSpace.exp ((t - u) • A) i j) * fun u : ℝ ↦ e u j := by
    ext u; simp [Matrix.mulVec, dotProduct]
  rw [hfun]
  refine hsum.congr_deriv ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Pi.sub_apply, neg_mul, mul_sub]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, add_comm]
  congr 1
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]

/-- **Duhamel variation-of-constants formula**: if `e'(τ) = A *ᵥ e(τ) + r(τ)` on `[0, t]` and `r`
is continuous on `[0, t]`, then `e(t) - e^{t A} e(0) = ∫_0^t e^{(t - τ) A} r(τ) dτ`. -/
theorem duhamel_integral_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {e r : ℝ → ι → ℝ} {t : ℝ}
    (he : ∀ τ ∈ Set.uIcc 0 t, HasDerivAt e (A *ᵥ e τ + r τ) τ)
    (hr : ContinuousOn r (Set.uIcc 0 t)) :
    e t - NormedSpace.exp (t • A) *ᵥ e 0 =
      ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((t - τ) • A) *ᵥ r τ := by
  let g : ℝ → ι → ℝ := fun u ↦ NormedSpace.exp ((t - u) • A) *ᵥ e u
  have hg_deriv : ∀ τ ∈ Set.uIcc 0 t,
      HasDerivAt g (NormedSpace.exp ((t - τ) • A) *ᵥ r τ) τ := by
    intro τ hτ
    have hd := hasDerivAt_exp_sub_smul_mulVec A t (he τ hτ)
    have hsimp : (A *ᵥ e τ + r τ) - A *ᵥ e τ = r τ := add_sub_cancel_left _ _
    rwa [hsimp] at hd
  have hexp_cont : Continuous (fun u : ℝ ↦ NormedSpace.exp ((t - u) • A)) :=
    (Matrix.continuous_exp_smul A).comp (continuous_const.sub continuous_id)
  have hint_cont : ContinuousOn (fun τ : ℝ ↦ NormedSpace.exp ((t - τ) • A) *ᵥ r τ)
      (Set.uIcc 0 t) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
    exact ((continuous_apply j).comp ((continuous_apply i).comp hexp_cont)).continuousOn.mul
      ((continuous_apply j).comp_continuousOn hr)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hint_cont.intervalIntegrable
  have hgt : g t = e t := by simp [g, NormedSpace.exp_zero]
  have hg0 : g 0 = NormedSpace.exp (t • A) *ᵥ e 0 := by simp [g]
  rw [hftc, hgt, hg0]

/-- $L^\infty$ norm bound on a zero-initial-value Duhamel integral when `‖r(τ)‖ ≤ g(τ)`. -/
theorem norm_duhamel_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {e r : ℝ → ι → ℝ} {g : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (he0 : e 0 = 0)
    (he : ∀ τ ∈ Set.Icc 0 t, HasDerivAt e (A *ᵥ e τ + r τ) τ)
    (hr : ContinuousOn r (Set.Icc 0 t))
    (hg_int : IntervalIntegrable g MeasureTheory.volume 0 t)
    (hr_le : ∀ τ ∈ Set.Ioc 0 t, ‖r τ‖ ≤ g τ) :
    (open scoped Matrix.Norms.Operator in
      ‖e t‖ ≤ ∫ τ in (0 : ℝ)..t, g τ * ‖NormedSpace.exp ((t - τ) • A)‖) := by
  open scoped Matrix.Norms.Operator in
  have huIcc : Set.uIcc 0 t = Set.Icc 0 t := Set.uIcc_of_le ht
  have hduh := duhamel_integral_eq A (huIcc ▸ he) (huIcc ▸ hr)
  rw [he0, Matrix.mulVec_zero, sub_zero] at hduh
  rw [hduh]
  have hexp_norm_cont : Continuous (fun τ : ℝ ↦ ‖NormedSpace.exp ((t - τ) • A)‖) :=
    continuous_norm.comp ((Matrix.continuous_exp_smul A).comp (continuous_const.sub continuous_id))
  refine intervalIntegral.norm_integral_le_of_norm_le ht
    (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
    (hg_int.mul_continuousOn hexp_norm_cont.continuousOn)
  calc
    ‖NormedSpace.exp ((t - τ) • A) *ᵥ r τ‖
        ≤ ‖NormedSpace.exp ((t - τ) • A)‖ * ‖r τ‖ := Matrix.linfty_opNorm_mulVec _ _
    _ ≤ ‖NormedSpace.exp ((t - τ) • A)‖ * g τ :=
        mul_le_mul_of_nonneg_left (hr_le τ hτ) (norm_nonneg _)
    _ = g τ * ‖NormedSpace.exp ((t - τ) • A)‖ := mul_comm _ _

/-- Exponential $L^\infty$ operator-norm decay `‖e^{t A}‖ ≤ K e^{-α t}` for every Hurwitz-stable
real matrix `A`. -/
theorem exists_linfty_opNorm_exp_decay_of_isHurwitzStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
      (open scoped Matrix.Norms.Operator in
        ‖NormedSpace.exp (t • A)‖ ≤ K * Real.exp (-α * t)) := by
  open scoped Matrix.Norms.Operator in
  obtain ⟨K, α, hK, hα, hdecay⟩ := hA.exists_exp_decay
  refine ⟨K, α, hK, hα, fun t ht ↦ ?_⟩
  refine linfty_opNorm_le_of_mulVec_le _ (by positivity) fun v ↦ ?_
  let x : ℝ → ι → ℝ := fun s ↦ NormedSpace.exp (s • A) *ᵥ v
  have hx : ∀ s : ℝ, HasDerivAt x (A *ᵥ x s) s := by
    intro s
    have hd := Matrix.hasDerivAt_exp_smul_left A s
    refine hasDerivAt_pi.2 fun i ↦ ?_
    have hsum := HasDerivAt.sum fun (j : ι) (_ : j ∈ Finset.univ) ↦
      (hasDerivAt_pi.1 (hasDerivAt_pi.1 hd i) j).mul_const (v j)
    have hfun : (fun s : ℝ ↦ x s i) = ∑ j : ι, fun s : ℝ ↦ NormedSpace.exp (s • A) i j * v j := by
      ext s; simp [x, Matrix.mulVec, dotProduct]
    rw [hfun]
    refine hsum.congr_deriv ?_
    simp only [x, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
      mul_assoc]
    rw [Finset.sum_comm]
  have hx0 : x 0 = v := by simp [x, NormedSpace.exp_zero]
  simpa [x, hx0] using hdecay t ht x hx

/-- For any Hurwitz-stable real matrix `A`, `τ ↦ ‖e^{τ A}‖` is Bochner integrable on `(0, ∞)`. -/
theorem integrableOn_linfty_opNorm_exp_of_isHurwitzStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) :
    (open scoped Matrix.Norms.Operator in
      IntegrableOn (fun t : ℝ ↦ ‖NormedSpace.exp (t • A)‖) (Set.Ioi 0)) := by
  open scoped Matrix.Norms.Operator in
  obtain ⟨K, α, hK, hα, hdecay⟩ := exists_linfty_opNorm_exp_decay_of_isHurwitzStable hA
  have hdom : IntegrableOn (fun t : ℝ ↦ K * Real.exp (-α * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul K
  have hcont : Continuous (fun t : ℝ ↦ ‖NormedSpace.exp (t • A)‖) :=
    continuous_norm.comp (Matrix.continuous_exp_smul A)
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact hdecay t (le_of_lt ht)

/-- For any Hurwitz-stable real matrix `A`, `∫_0^t ‖e^{τ A}‖ dτ` converges as `t → ∞` to a
nonnegative limit. -/
theorem tendsto_integral_linfty_opNorm_exp_of_isHurwitzStable {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) :
    (open scoped Matrix.Norms.Operator in
      ∃ B : ℝ, 0 ≤ B ∧
        Filter.Tendsto (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, ‖NormedSpace.exp (τ • A)‖)
          Filter.atTop (nhds B)) := by
  open scoped Matrix.Norms.Operator in
  have hfi := integrableOn_linfty_opNorm_exp_of_isHurwitzStable hA
  refine ⟨∫ τ in Set.Ioi (0 : ℝ), ‖NormedSpace.exp (τ • A)‖, ?_, ?_⟩
  · exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _
  · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hfi tendsto_id

end MatrixExponentialDuhamel

/-! ### Part 2: Solution Error, MVT Intermediate State Matrix, and Error Dynamics -/

section ErrorDynamicsMVT

variable {Vs Vw E : Type*}

/-- Joint state discrepancy $\bm{e} = (\bm{\rho}, \varphi) - (\bm{\rho}_{\mathrm{lin}},
\varphi_{\mathrm{lin}})$ between the nonlinear and linearized network trajectories. -/
def stateError (ρ ρLin : Vw → ℝ) (φ φLin : E → ℝ) : Vw ⊕ E → ℝ :=
  Sum.elim ρ φ - Sum.elim ρLin φLin

lemma stateError_def (ρ ρLin : Vw → ℝ) (φ φLin : E → ℝ) :
    stateError ρ ρLin φ φLin = Sum.elim ρ φ - Sum.elim ρLin φLin := by rw [stateError]

@[simp, grind =] lemma stateError_inl (ρ ρLin : Vw → ℝ) (φ φLin : E → ℝ) (j : Vw) :
    stateError ρ ρLin φ φLin (Sum.inl j) = ρ j - ρLin j := by rw [stateError_def]; rfl

@[simp, grind =] lemma stateError_inr (ρ ρLin : Vw → ℝ) (φ φLin : E → ℝ) (k : E) :
    stateError ρ ρLin φ φLin (Sum.inr k) = φ k - φLin k := by rw [stateError_def]; rfl

@[simp, grind =] lemma stateError_self (ρ : Vw → ℝ) (φ : E → ℝ) :
    stateError ρ ρ φ φ = 0 := by rw [stateError_def, sub_self]

/-- The $L^\infty$ supremum norm of `stateError ρ ρLin φ φLin` equals
`max ‖ρ - ρLin‖ ‖φ - φLin‖`. -/
theorem norm_stateError [Fintype Vw] [Fintype E] (ρ ρLin : Vw → ℝ) (φ φLin : E → ℝ) :
    ‖stateError ρ ρLin φ φLin‖ = max ‖ρ - ρLin‖ ‖φ - φLin‖ := by
  have h : stateError ρ ρLin φ φLin = Sum.elim (ρ - ρLin) (φ - φLin) := by
    ext u; rcases u with j | k <;> simp
  rw [h, norm_sumElim]

section EdgeStarJacobians
variable [Fintype E] [DecidableEq E] (G : GasNetwork Vs Vw E)

/-- Mean-Value-Theorem diagonal friction-density Jacobian matrix
$\alpha^* = K\,\mathrm{diag}((\varphi^* / Q_\ell \bm{\rho}^*)^2)$. -/
noncomputable def edgeAlphaStar (ρEdgeStar φStar : E → ℝ) : Matrix E E ℝ :=
  G.frictionMatrix * Matrix.diagonal fun k ↦ (φStar k / ρEdgeStar k) ^ 2

lemma edgeAlphaStar_def (ρEdgeStar φStar : E → ℝ) :
    G.edgeAlphaStar ρEdgeStar φStar =
      G.frictionMatrix * Matrix.diagonal fun k ↦ (φStar k / ρEdgeStar k) ^ 2 := by
  rw [edgeAlphaStar]

@[simp, grind =] lemma edgeAlphaStar_apply_self (ρEdgeStar φStar : E → ℝ) (k : E) :
    G.edgeAlphaStar ρEdgeStar φStar k k =
      (G.friction k / (2 * G.diameter k)) * (φStar k / ρEdgeStar k) ^ 2 := by
  rw [edgeAlphaStar_def, frictionMatrix_def, Matrix.diagonal_mul_diagonal]
  simp

/-- Mean-Value-Theorem diagonal friction-flux Jacobian matrix
$\beta^* = 2 K\,\mathrm{diag}(\varphi^* / Q_\ell \bm{\rho}^*)$. -/
noncomputable def edgeBetaStar (ρEdgeStar φStar : E → ℝ) : Matrix E E ℝ :=
  (2 : ℝ) • G.frictionMatrix * Matrix.diagonal fun k ↦ φStar k / ρEdgeStar k

lemma edgeBetaStar_def (ρEdgeStar φStar : E → ℝ) :
    G.edgeBetaStar ρEdgeStar φStar =
      (2 : ℝ) • G.frictionMatrix * Matrix.diagonal fun k ↦ φStar k / ρEdgeStar k := by
  rw [edgeBetaStar]

@[simp, grind =] lemma edgeBetaStar_apply_self (ρEdgeStar φStar : E → ℝ) (k : E) :
    G.edgeBetaStar ρEdgeStar φStar k k =
      (G.friction k / G.diameter k) * (φStar k / ρEdgeStar k) := by
  have hd : G.diameter k ≠ 0 := G.diameter_ne_zero k
  rw [edgeBetaStar_def, frictionMatrix_def, ← Matrix.diagonal_smul, Matrix.diagonal_mul_diagonal]
  simp only [Matrix.diagonal_apply_eq, Pi.smul_apply, smul_eq_mul]
  field_simp

end EdgeStarJacobians

section StateMatrixStarAndResidual
variable [Fintype Vw] [DecidableEq Vw] [Fintype E] [DecidableEq E] (G : GasNetwork Vs Vw E)

/-- Mean-Value-Theorem intermediate block state matrix $A^*$ (`\eqref{eq:state_matrix_A_star}`). -/
noncomputable def stateMatrixStar (ρEdgeStar φStar μBar : E → ℝ) :
    Matrix (Vw ⊕ E) (Vw ⊕ E) ℝ :=
  Matrix.fromBlocks 0 (G.massMatrix⁻¹ * G.signedIncidenceᵀ * G.areaMatrix)
    (G.edgeAlphaStar ρEdgeStar φStar * G.posIncidence -
      G.soundSpeed ^ 2 • (G.lengthMatrix⁻¹ * G.withdrawalIncidence μBar))
    (-G.edgeBetaStar ρEdgeStar φStar)

lemma stateMatrixStar_def (ρEdgeStar φStar μBar : E → ℝ) :
    G.stateMatrixStar ρEdgeStar φStar μBar =
      Matrix.fromBlocks 0 (G.massMatrix⁻¹ * G.signedIncidenceᵀ * G.areaMatrix)
        (G.edgeAlphaStar ρEdgeStar φStar * G.posIncidence -
          G.soundSpeed ^ 2 • (G.lengthMatrix⁻¹ * G.withdrawalIncidence μBar))
        (-G.edgeBetaStar ρEdgeStar φStar) := by rw [stateMatrixStar]

/-- Exact block difference $A^* - \overline{A}$ (`\eqref{eq:state_matrix_difference}`). -/
theorem stateMatrixStar_sub_stateMatrix (ρEdgeStar φStar φBar μBar : E → ℝ)
    (ρNom : Vw → ℝ) :
    G.stateMatrixStar ρEdgeStar φStar μBar - G.stateMatrix ρNom φBar μBar =
      Matrix.fromBlocks 0 0
        ((G.edgeAlphaStar ρEdgeStar φStar - G.nominalAlpha ρNom φBar) * G.posIncidence)
        (-(G.edgeBetaStar ρEdgeStar φStar - G.nominalBeta ρNom φBar)) := by
  rw [stateMatrixStar_def, stateMatrix_def]
  ext u v; rcases u with j₁ | k₁ <;> rcases v with j₂ | k₂ <;> simp [Matrix.sub_mul]
  ring

/-- MVT-independent nonlinear-minus-linear forcing residual
$\bm{r}(\bm{\rho}, \varphi) = f(\bm{\rho}, \varphi, \overline{\mu}, \overline{\bm{s}}, 0) -
f_{\mathrm{lin}}(\bm{\rho}, \varphi, \overline{\mu}, \overline{\bm{s}}, 0)$. -/
noncomputable def stateErrorRemainder [Fintype Vs]
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρ : Vw → ℝ) (φ : E → ℝ) : Vw ⊕ E → ℝ :=
  G.nonlinearStateRhs ρ φ μBar sBar 0 -
    G.linearStateRhs ρBar φBar μBar sBar ρ φ μBar sBar 0

lemma stateErrorRemainder_def [Fintype Vs]
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρ : Vw → ℝ) (φ : E → ℝ) :
    G.stateErrorRemainder ρBar φBar μBar sBar ρ φ =
      G.nonlinearStateRhs ρ φ μBar sBar 0 -
        G.linearStateRhs ρBar φBar μBar sBar ρ φ μBar sBar 0 := by rw [stateErrorRemainder]

@[simp, grind =] lemma stateErrorRemainder_inl [Fintype Vs]
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρ : Vw → ℝ) (φ : E → ℝ) (j : Vw) :
    G.stateErrorRemainder ρBar φBar μBar sBar ρ φ (Sum.inl j) = 0 := by
  simp [stateErrorRemainder_def, nonlinearDensityRhs_def, linearStateRhs_def,
    stateMatrix_mulVec_sumElim, Matrix.mul_assoc]

/-- Decomposition of the difference between nonlinear and fixed-control linearized vector fields
into $\overline{A}\bm{e} + \bm{r}(\bm{\rho}, \varphi)$. -/
theorem nonlinearStateRhs_sub_linearStateRhs [Fintype Vs]
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρ ρLin : Vw → ℝ) (φ φLin : E → ℝ) (w : Vw → ℝ) :
    G.nonlinearStateRhs ρ φ μBar sBar w -
        G.linearStateRhs ρBar φBar μBar sBar ρLin φLin μBar sBar w =
      G.stateMatrix ρBar φBar μBar *ᵥ stateError ρ ρLin φ φLin +
        G.stateErrorRemainder ρBar φBar μBar sBar ρ φ := by
  ext u; rcases u with j | k
  · simp [stateErrorRemainder_inl, nonlinearDensityRhs_def, linearStateRhs_def,
      stateMatrix_mulVec_sumElim, stateError_def, Matrix.mulVec_sub, Matrix.mul_assoc]
  · simp [stateErrorRemainder_def, nonlinearStateRhs_inr, linearStateRhs_def,
      stateMatrix_mulVec_sumElim, stateError_def, Matrix.mulVec_sub]
    ring

/-- Along any continuous trajectory $(\bm{\rho}, \varphi)$ with $\bm{\rho}(t) > 0$ on `I`,
`t ↦ G.stateErrorRemainder ρBar φBar μBar sBar (ρ t) (φ t)` is continuous on `I`. -/
theorem continuousOn_stateErrorRemainder [Fintype Vs]
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    {ρ : ℝ → Vw → ℝ} {φ : ℝ → E → ℝ} {I : Set ℝ}
    (hρ_pos : ∀ t ∈ I, ∀ j : Vw, 0 < ρ t j)
    (hρ_cont : ContinuousOn ρ I) (hφ_cont : ContinuousOn φ I) :
    ContinuousOn (fun t : ℝ ↦ G.stateErrorRemainder ρBar φBar μBar sBar (ρ t) (φ t)) I := by
  refine continuousOn_pi.mpr fun u ↦ ?_
  rcases u with j | k
  · simp only [stateErrorRemainder_inl]; exact continuousOn_const
  · have hρj : ContinuousOn (fun t : ℝ ↦ ρ t (G.dstWithdrawal k)) I :=
      (continuous_apply (G.dstWithdrawal k)).comp_continuousOn hρ_cont
    have hφk : ContinuousOn (fun t : ℝ ↦ φ t k) I :=
      (continuous_apply k).comp_continuousOn hφ_cont
    have hsrc : ContinuousOn (fun t : ℝ ↦ Sum.elim sBar (ρ t) (G.src k)) I := by
      rcases G.src k with i | j'
      · exact continuousOn_const
      · exact (continuous_apply j').comp_continuousOn hρ_cont
    have hnonlin_k : ContinuousOn
        (fun t : ℝ ↦ G.nonlinearFluxRhs (ρ t) (φ t) μBar sBar k) I := by
      have heq : (fun t : ℝ ↦ G.nonlinearFluxRhs (ρ t) (φ t) μBar sBar k) =
          fun t ↦ -(G.soundSpeed ^ 2) * (ρ t (G.dstWithdrawal k) -
            μBar k * Sum.elim sBar (ρ t) (G.src k)) / G.length k -
            (G.friction k / (2 * G.diameter k)) * (φ t k * |φ t k| / ρ t (G.dstWithdrawal k)) :=
        funext fun t ↦ G.nonlinearFluxRhs_apply (ρ t) (φ t) μBar sBar k
      rw [heq]
      refine ((continuousOn_const.mul (hρj.sub (continuousOn_const.mul hsrc))).div_const _).sub ?_
      refine continuousOn_const.mul ((hφk.mul (continuous_abs.comp_continuousOn hφk)).div hρj ?_)
      exact fun t ht ↦ (hρ_pos t ht (G.dstWithdrawal k)).ne'
    have hlin_k : ContinuousOn (fun t : ℝ ↦
        G.linearStateRhs ρBar φBar μBar sBar (ρ t) (φ t) μBar sBar 0 (Sum.inr k)) I := by
      simp only [linearStateRhs_def, Pi.add_apply, Pi.sub_apply, Sum.elim_inr,
        G.stateMatrix_mulVec_sumElim, Matrix.mulVec, dotProduct]
      refine (((continuousOn_finsetSum Finset.univ fun j _ ↦
        continuousOn_const.mul ((continuous_apply j).comp_continuousOn hρ_cont)).sub
        (continuousOn_finsetSum Finset.univ fun k' _ ↦
          continuousOn_const.mul ((continuous_apply k').comp_continuousOn hφ_cont))).sub
        continuousOn_const).add continuousOn_const
    have hsub : ContinuousOn
        (fun t : ℝ ↦ G.nonlinearFluxRhs (ρ t) (φ t) μBar sBar k -
          G.linearStateRhs ρBar φBar μBar sBar (ρ t) (φ t) μBar sBar 0 (Sum.inr k)) I :=
      hnonlin_k.sub hlin_k
    simpa only [stateErrorRemainder_def, Pi.sub_apply, nonlinearStateRhs_inr] using hsub

private lemma exists_segment_mean_value_sq_div {r₀ r₁ q₀ q₁ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      let rStar := (1 - θ) * r₀ + θ * r₁
      let qStar := (1 - θ) * q₀ + θ * q₁
      q₁ ^ 2 / r₁ - q₀ ^ 2 / r₀ =
        -(qStar / rStar) ^ 2 * (r₁ - r₀) + 2 * (qStar / rStar) * (q₁ - q₀) := by
  let rSeg : ℝ → ℝ := fun θ ↦ (1 - θ) * r₀ + θ * r₁
  let qSeg : ℝ → ℝ := fun θ ↦ (1 - θ) * q₀ + θ * q₁
  let h : ℝ → ℝ := fun θ ↦ qSeg θ ^ 2 / rSeg θ
  let h' : ℝ → ℝ := fun θ ↦ -(qSeg θ / rSeg θ) ^ 2 * (r₁ - r₀) + 2 * (qSeg θ / rSeg θ) * (q₁ - q₀)
  have hr_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 < rSeg θ := by
    intro θ hθ
    by_cases hθ0 : θ = 0
    · subst hθ0; simp [rSeg, hr₀]
    · have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
      have hθpos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ0)
      have ha : 0 ≤ (1 - θ) * r₀ := mul_nonneg h1 hr₀.le
      have hb : 0 < θ * r₁ := mul_pos hθpos hr₁
      dsimp only [rSeg]; linarith
  have hcont : ContinuousOn h (Set.Icc 0 1) := by
    have hr_cont : Continuous rSeg :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have hq_cont : Continuous qSeg :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    exact (hq_cont.pow 2).continuousOn.div hr_cont.continuousOn fun θ hθ ↦ (hr_pos θ hθ).ne'
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (h' θ) θ := by
    intro θ hθ
    have hrθ : rSeg θ ≠ 0 := (hr_pos θ ⟨hθ.1.le, hθ.2.le⟩).ne'
    have hdr : HasDerivAt rSeg (r₁ - r₀) θ := by
      have hd := (((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).mul_const r₀).add
        ((hasDerivAt_id θ).mul_const r₁)
      refine hd.congr_deriv ?_
      ring
    have hdq : HasDerivAt qSeg (q₁ - q₀) θ := by
      have hd := (((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).mul_const q₀).add
        ((hasDerivAt_id θ).mul_const q₁)
      refine hd.congr_deriv ?_
      ring
    have hdq2 : HasDerivAt (fun u : ℝ ↦ qSeg u ^ 2) (2 * qSeg θ * (q₁ - q₀)) θ := by
      refine ((hasDerivAt_pow 2 (qSeg θ)).comp θ hdq).congr_deriv ?_
      simp
    refine (hdq2.div hdr hrθ).congr_deriv ?_
    dsimp only [h']; field_simp; ring
  obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope h h' zero_lt_one hcont hderiv
  refine ⟨θ, ⟨hθ.1.le, hθ.2.le⟩, ?_⟩
  have hh0 : h 0 = q₀ ^ 2 / r₀ := by simp [h, rSeg, qSeg]
  have hh1 : h 1 = q₁ ^ 2 / r₁ := by simp [h, rSeg, qSeg]
  rw [hh1, hh0, sub_zero, div_one] at hslope
  exact hslope.symm

/-- **Mean-Value-Theorem representation of the nonlinear vector field and error residual**
(`\eqref{eq:mean_value_dynamics}`--`\eqref{eq:state_matrix_difference}`): for positive states
$(\bm{\rho}, \varphi)$ and $(\overline{\bm{\rho}}, \overline{\varphi})$, there exist intermediate
points $(\bm{\rho}^*_k, \varphi^*_k)$ on the line segment joining
$(\overline{\bm{\rho}}_{\mathrm{dst}(k)}, \overline{\varphi}_k)$ and
$(\bm{\rho}_{\mathrm{dst}(k)}, \varphi_k)$ such that `nonlinearStateRhs` takes the exact
quasi-linear form `\eqref{eq:mean_value_dynamics}` and `stateErrorRemainder` equals
`(A^* - \overline{A}) [\bm{\rho} - \overline{\bm{\rho}}; \varphi - \overline{\varphi}]`. -/
theorem exists_mvt_stateMatrix_representation [Fintype Vs]
    {ρBar : Vw → ℝ} (hρBar : ∀ j : Vw, 0 < ρBar j)
    {φBar : E → ℝ} (hφBar : ∀ k : E, 0 < φBar k)
    (μBar : E → ℝ) (sBar : Vs → ℝ)
    {ρ : Vw → ℝ} (hρ : ∀ j : Vw, 0 < ρ j)
    {φ : E → ℝ} (hφ : ∀ k : E, 0 < φ k) :
    ∃ ρEdgeStar φStar : E → ℝ,
      (∀ k : E, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
        ρEdgeStar k = (1 - θ) * ρBar (G.dstWithdrawal k) + θ * ρ (G.dstWithdrawal k) ∧
        φStar k = (1 - θ) * φBar k + θ * φ k) ∧
      (∀ w : Vw → ℝ,
        G.nonlinearStateRhs ρ φ μBar sBar w =
          G.stateMatrixStar ρEdgeStar φStar μBar *ᵥ Sum.elim ρ φ +
            Sum.elim (-G.massMatrix⁻¹ *ᵥ w)
              (-(G.soundSpeed ^ 2) •
                  (G.lengthMatrix⁻¹ *ᵥ (G.supplyIncidence μBar *ᵥ sBar)) -
                G.frictionMatrix *ᵥ
                  (fun k ↦ φBar k * |φBar k| / (G.posIncidence *ᵥ ρBar) k) -
                (G.edgeAlphaStar ρEdgeStar φStar * G.posIncidence) *ᵥ ρBar +
                G.edgeBetaStar ρEdgeStar φStar *ᵥ φBar)) ∧
      G.stateErrorRemainder ρBar φBar μBar sBar ρ φ =
        (G.stateMatrixStar ρEdgeStar φStar μBar - G.stateMatrix ρBar φBar μBar) *ᵥ
          Sum.elim (ρ - ρBar) (φ - φBar) := by
  have hseg : ∀ k : E, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      let rStar := (1 - θ) * ρBar (G.dstWithdrawal k) + θ * ρ (G.dstWithdrawal k)
      let qStar := (1 - θ) * φBar k + θ * φ k
      φ k ^ 2 / ρ (G.dstWithdrawal k) - φBar k ^ 2 / ρBar (G.dstWithdrawal k) =
        -(qStar / rStar) ^ 2 * (ρ (G.dstWithdrawal k) - ρBar (G.dstWithdrawal k)) +
          2 * (qStar / rStar) * (φ k - φBar k) :=
    fun k ↦ exists_segment_mean_value_sq_div
      (hρBar (G.dstWithdrawal k)) (hρ (G.dstWithdrawal k))
  let θChoice : E → ℝ := fun k ↦ Classical.choose (hseg k)
  let ρEdgeStar : E → ℝ := fun k ↦
    (1 - θChoice k) * ρBar (G.dstWithdrawal k) + θChoice k * ρ (G.dstWithdrawal k)
  let φStar : E → ℝ := fun k ↦ (1 - θChoice k) * φBar k + θChoice k * φ k
  have hθ_spec : ∀ k : E, θChoice k ∈ Set.Icc (0 : ℝ) 1 ∧
      φ k ^ 2 / ρ (G.dstWithdrawal k) - φBar k ^ 2 / ρBar (G.dstWithdrawal k) =
        -(φStar k / ρEdgeStar k) ^ 2 * (ρ (G.dstWithdrawal k) - ρBar (G.dstWithdrawal k)) +
          2 * (φStar k / ρEdgeStar k) * (φ k - φBar k) :=
    fun k ↦ Classical.choose_spec (hseg k)
  have hmvt : ∀ w : Vw → ℝ,
      G.nonlinearStateRhs ρ φ μBar sBar w =
        G.stateMatrixStar ρEdgeStar φStar μBar *ᵥ Sum.elim ρ φ +
          Sum.elim (-G.massMatrix⁻¹ *ᵥ w)
            (-(G.soundSpeed ^ 2) •
                (G.lengthMatrix⁻¹ *ᵥ (G.supplyIncidence μBar *ᵥ sBar)) -
              G.frictionMatrix *ᵥ
                (fun k ↦ φBar k * |φBar k| / (G.posIncidence *ᵥ ρBar) k) -
              (G.edgeAlphaStar ρEdgeStar φStar * G.posIncidence) *ᵥ ρBar +
              G.edgeBetaStar ρEdgeStar φStar *ᵥ φBar) := by
    intro w; ext u; rcases u with j | k
    · simp only [nonlinearStateRhs_inl, nonlinearDensityRhs_def, stateMatrixStar_def,
        Matrix.fromBlocks_mulVec, Sum.elim_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add,
        ← Matrix.mulVec_mulVec, sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg,
        Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply]
    · rw [nonlinearStateRhs_inr, G.nonlinearFluxRhs_apply, stateMatrixStar_def,
        edgeAlphaStar_def, edgeBetaStar_def]
      have hM : (G.withdrawalIncidence μBar *ᵥ ρ) k =
          ρ (G.dstWithdrawal k) - μBar k * Sum.elim (0 : Vs → ℝ) ρ (G.src k) := by
        have h0 := G.withdrawalIncidence_mulVec_add_supplyIncidence_mulVec_apply μBar ρ 0 k
        simpa [Matrix.mulVec_zero] using h0
      have hN : (G.supplyIncidence μBar *ᵥ sBar) k =
          μBar k * (Sum.elim (0 : Vs → ℝ) ρ (G.src k) - Sum.elim sBar ρ (G.src k)) := by
        have h1 := G.withdrawalIncidence_mulVec_add_supplyIncidence_mulVec_apply μBar ρ sBar k
        simp only [Pi.add_apply] at h1
        linarith [hM]
      have hφ_abs : φ k * |φ k| = φ k ^ 2 := by rw [abs_of_pos (hφ k)]; ring
      have hφBar_abs : φBar k * |φBar k| = φBar k ^ 2 := by rw [abs_of_pos (hφBar k)]; ring
      simp only [Pi.add_apply, Pi.sub_apply, Sum.elim_inr, Matrix.fromBlocks_mulVec,
        Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.neg_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec,
        G.inv_lengthMatrix, frictionMatrix_def, ← Matrix.diagonal_smul,
        Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal, posIncidence_mulVec_apply,
        hM, hN, hφ_abs, hφBar_abs, div_eq_inv_mul]
      have hmul := congrArg (fun x ↦ (G.friction k / (2 * G.diameter k)) * x) (hθ_spec k).2
      simp only [div_eq_inv_mul] at hmul
      linarith
  refine ⟨ρEdgeStar, φStar, fun k ↦ ⟨θChoice k, (hθ_spec k).1, rfl, rfl⟩, hmvt, ?_⟩
  rw [stateErrorRemainder_def, hmvt 0, G.linearStateRhs_fixed_control]
  have hsum : Sum.elim ρ φ - Sum.elim ρBar φBar = Sum.elim (ρ - ρBar) (φ - φBar) := by
    ext u; rcases u with j | k <;> rfl
  rw [Matrix.sub_mulVec, ← hsum]
  ext u; rcases u with j | k
  · simp [stateMatrixStar_def, stateMatrix_def, Matrix.fromBlocks_mulVec]
  · simp only [Pi.add_apply, Pi.sub_apply, Sum.elim_inr, stateMatrixStar_def, stateMatrix_def,
      Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.sub_mulVec,
      Matrix.neg_mulVec, Pi.neg_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
    ring

end StateMatrixStarAndResidual

end ErrorDynamicsMVT

end GasNetwork

end Papers.arxiv_2305_06658
