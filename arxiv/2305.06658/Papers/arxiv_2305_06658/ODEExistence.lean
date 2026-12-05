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

public import Papers.arxiv_2305_06658.ErrorAnalysis

import PaperLib.Probability.MarkovProcess.MatrixUniformization
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Existence and Uniqueness for the Nonlinear and Adaptive Linearized Network ODEs

This module establishes well-posedness (existence and uniqueness of initial-value solutions) for
both the adaptive linearized state-space ODE (`IsInertialLinearODESolution`) and the nonlinear
inertial pipeline-network ODE (`IsInertialNonlinearODESolution`), and combines these with
Theorems 2 and 3 from `ErrorAnalysis` for arbitrary finite pipeline networks under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `GasNetwork.exists_isInertialLinearODESolution`,
  `GasNetwork.isInertialLinearODESolution_unique_Icc`,
  `GasNetwork.existsUnique_isInertialLinearODESolution`: global existence and uniqueness for the
  adaptive linearized network ODE via variation of constants.
* `GasNetwork.exists_isInertialNonlinearODESolution_local`,
  `GasNetwork.exists_isInertialNonlinearODESolution_Icc`,
  `GasNetwork.isInertialNonlinearODESolution_unique_Icc`: local existence (via Picard-Lindelöf)
  and uniqueness on compact intervals for the nonlinear inertial network ODE.
* `GasNetwork.exists_ivp_solutions_stateError_norm_le_uniform`,
  `GasNetwork.exists_ivp_solutions_stateError_norm_le_timeVarying`,
  `GasNetwork.unitSubsonicPipe_timeVarying_ivp_witness`,
  `GasNetwork.unitSubsonicPipe_timeVarying_envelope_ivp_witness`: arbitrary-network IVP
  instantiations of Theorems 2 and 3 and concrete non-equilibrium time-varying witnesses.
-/

public section

namespace Papers.arxiv_2305_06658

open Filter MeasureTheory Metric Set
open scoped Matrix NNReal Topology

namespace GasNetwork

/-! ### Part 1: Global Existence and Uniqueness for the Adaptive Linearized Network ODE -/

section LinearODEExistence

variable {Vs Vw E : Type*} [Fintype Vs] [Fintype Vw] [DecidableEq Vw] [Fintype E] [DecidableEq E]

private lemma continuousOn_finsetSum {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_const_mulVec {m n : Type*} [Fintype n] (M : Matrix m n ℝ)
    {f : ℝ → n → ℝ} (hf : Continuous f) : Continuous (fun t ↦ M *ᵥ f t) :=
  continuous_pi fun _ ↦ continuousOn_univ.mp (continuousOn_finsetSum Finset.univ fun j _ ↦
    (continuous_const.mul ((continuous_apply j).comp hf)).continuousOn)

private lemma continuous_exp_neg_smul_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {b : ℝ → ι → ℝ} (hb : Continuous b) :
    Continuous (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • A) *ᵥ b τ) := by
  have hexp := (Matrix.continuous_exp_smul A).comp continuous_neg
  exact continuous_pi fun i ↦ continuousOn_univ.mp (continuousOn_finsetSum Finset.univ fun j _ ↦
    (((continuous_apply j).comp ((continuous_apply i).comp hexp)).mul
      ((continuous_apply j).comp hb)).continuousOn)

private lemma hasDerivAt_exp_smul_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {y : ℝ → ι → ℝ} {y' : ι → ℝ} {t : ℝ} (hy : HasDerivAt y y' t) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) *ᵥ y u)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ y t) + NormedSpace.exp (t • A) *ᵥ y') t := by
  have hexp := Matrix.hasDerivAt_exp_smul_left A t
  refine hasDerivAt_pi.2 fun i ↦ ?_
  have hsum := HasDerivAt.sum fun (j : ι) (_ : j ∈ Finset.univ) ↦
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hexp i) j).mul (hasDerivAt_pi.1 hy j)
  have hfun : (fun u : ℝ ↦ (NormedSpace.exp (u • A) *ᵥ y u) i) =
      ∑ j : ι, (fun u : ℝ ↦ NormedSpace.exp (u • A) i j) * fun u : ℝ ↦ y u j := by
    ext u; simp [Matrix.mulVec, dotProduct]
  rw [hfun]; refine hsum.congr_deriv ?_
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_add_distrib]; congr 1; rw [Finset.sum_comm]

private lemma hasDerivAt_exp_neg_smul_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {d : ℝ → ι → ℝ} {d' : ι → ℝ} {t : ℝ} (hd : HasDerivAt d d' t) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • A) *ᵥ d u)
      (NormedSpace.exp ((-t) • A) *ᵥ (d' - A *ᵥ d t)) t := by
  have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • A))
      (-(NormedSpace.exp ((-t) • A) * A)) t := by
    open scoped Matrix.Norms.Operator in
    refine ((Matrix.hasDerivAt_exp_smul A (-t)).scomp t (hasDerivAt_neg t)).congr_deriv ?_; simp
  refine hasDerivAt_pi.2 fun i ↦ ?_
  have hsum := HasDerivAt.sum fun (j : ι) (_ : j ∈ Finset.univ) ↦
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hexp i) j).mul (hasDerivAt_pi.1 hd j)
  have hfun : (fun u : ℝ ↦ (NormedSpace.exp ((-u) • A) *ᵥ d u) i) =
      ∑ j : ι, (fun u : ℝ ↦ NormedSpace.exp ((-u) • A) i j) * fun u : ℝ ↦ d u j := by
    ext u; simp [Matrix.mulVec, dotProduct]
  rw [hfun]; refine hsum.congr_deriv ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Pi.sub_apply, neg_mul, mul_sub]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, add_comm]; congr 1
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]

private lemma exists_linear_ode_solution {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) {b : ℝ → ι → ℝ} (hb : Continuous b) (t₀ : ℝ) (x₀ : ι → ℝ) :
    ∃ x : ℝ → ι → ℝ, x t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt x (A *ᵥ x t + b t) t := by
  classical
  let g : ℝ → ι → ℝ := fun τ ↦ NormedSpace.exp ((-τ) • A) *ᵥ b τ
  have hg : Continuous g := continuous_exp_neg_smul_mulVec A hb
  let x : ℝ → ι → ℝ := fun t ↦ NormedSpace.exp (t • A) *ᵥ
    (NormedSpace.exp ((-t₀) • A) *ᵥ x₀ + ∫ τ in t₀..t, g τ)
  refine ⟨x, ?_, fun t ↦ ?_⟩
  · simp only [x, intervalIntegral.integral_same, add_zero, Matrix.mulVec_mulVec,
      ← Matrix.exp_add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  · have hy := (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable t₀ t)
      (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt).const_add
      (NormedSpace.exp ((-t₀) • A) *ᵥ x₀)
    have hcancel : NormedSpace.exp (t • A) *ᵥ g t = b t := by
      simp only [g, Matrix.mulVec_mulVec, ← Matrix.exp_add_smul, add_neg_cancel, zero_smul,
        NormedSpace.exp_zero, Matrix.one_mulVec]
    simpa only [x, hcancel] using hasDerivAt_exp_smul_mulVec A hy

private noncomputable def linearForcing (G : GasNetwork Vs Vw E)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (μ : ℝ → E → ℝ) (s : ℝ → Vs → ℝ) (w : ℝ → Vw → ℝ) (t : ℝ) : Vw ⊕ E → ℝ :=
  -Sum.elim (G.massMatrix⁻¹ *ᵥ w t) (G.soundSpeed ^ 2 • (G.lengthMatrix⁻¹ *ᵥ
    (G.supplyIncidence (μ t) *ᵥ sBar + G.withdrawalIncidence (μ t) *ᵥ ρBar +
      G.supplyIncidence μBar *ᵥ s t))) + G.nominalOffset ρBar φBar μBar sBar

private lemma linearStateRhs_eq_stateMatrix_add_forcing (G : GasNetwork Vs Vw E)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρ : Vw → ℝ) (φ : E → ℝ) (μ : ℝ → E → ℝ) (s : ℝ → Vs → ℝ) (w : ℝ → Vw → ℝ) (t : ℝ) :
    G.linearStateRhs ρBar φBar μBar sBar ρ φ (μ t) (s t) (w t) =
      G.stateMatrix ρBar φBar μBar *ᵥ Sum.elim ρ φ +
        linearForcing G ρBar φBar μBar sBar μ s w t := by
  ext u; simp only [linearStateRhs_def, linearForcing, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

private lemma continuous_linearForcing (G : GasNetwork Vs Vw E)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    {μ : ℝ → E → ℝ} {s : ℝ → Vs → ℝ} {w : ℝ → Vw → ℝ}
    (hμ : Continuous μ) (hs : Continuous s) (hw : Continuous w) :
    Continuous (linearForcing G ρBar φBar μBar sBar μ s w) := by
  have h1 := continuous_const_mulVec G.massMatrix⁻¹ hw
  have h2 : Continuous (fun t ↦
      G.supplyIncidence (μ t) *ᵥ sBar + G.withdrawalIncidence (μ t) *ᵥ ρBar) := by
    refine continuous_pi fun k ↦ ?_
    have hfun : (fun t ↦ (G.supplyIncidence (μ t) *ᵥ sBar +
        G.withdrawalIncidence (μ t) *ᵥ ρBar) k) =
        fun t ↦ ρBar (G.dstWithdrawal k) - μ t k * Sum.elim sBar ρBar (G.src k) := by
      ext t; rw [add_comm]
      exact G.withdrawalIncidence_mulVec_add_supplyIncidence_mulVec_apply (μ t) ρBar sBar k
    rw [hfun]; exact continuous_const.sub (((continuous_apply k).comp hμ).mul continuous_const)
  have h4 := (continuous_const_mulVec G.lengthMatrix⁻¹
    (h2.add (continuous_const_mulVec (G.supplyIncidence μBar) hs))).const_smul (G.soundSpeed ^ 2)
  refine continuous_pi fun u ↦ ?_
  rcases u with j | k
  · simp only [linearForcing, Pi.add_apply, Pi.neg_apply, Sum.elim_inl]
    exact ((continuous_apply j).comp h1).neg.add continuous_const
  · simp only [linearForcing, Pi.add_apply, Pi.neg_apply, Sum.elim_inr]
    exact ((continuous_apply k).comp h4).neg.add continuous_const

/-- Global existence of a solution to the adaptive linearized inertial network ODE on `ℝ` for
continuous compressor, supply, and withdrawal profiles. -/
theorem exists_isInertialLinearODESolution (G : GasNetwork Vs Vw E)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    {μ : ℝ → E → ℝ} {s : ℝ → Vs → ℝ} {w : ℝ → Vw → ℝ}
    (hμ : Continuous μ) (hs : Continuous s) (hw : Continuous w)
    (t₀ : ℝ) (ρ₀ : Vw → ℝ) (φ₀ : E → ℝ) :
    ∃ (ρ : ℝ → Vw → ℝ) (φ : ℝ → E → ℝ), ρ t₀ = ρ₀ ∧ φ t₀ = φ₀ ∧
      G.IsInertialLinearODESolution ρBar φBar μBar sBar ρ φ μ s w Set.univ := by
  obtain ⟨x, hx₀, hderiv⟩ := exists_linear_ode_solution (G.stateMatrix ρBar φBar μBar)
    (continuous_linearForcing G ρBar φBar μBar sBar hμ hs hw) t₀ (Sum.elim ρ₀ φ₀)
  refine ⟨fun t j ↦ x t (Sum.inl j), fun t k ↦ x t (Sum.inr k),
    funext fun j ↦ congr_fun hx₀ (Sum.inl j), funext fun k ↦ congr_fun hx₀ (Sum.inr k),
    fun t _ ↦ ?_⟩
  have helim : (fun τ ↦ Sum.elim (fun j ↦ x τ (Sum.inl j)) (fun k ↦ x τ (Sum.inr k))) = x := by
    ext τ u; rcases u with j | k <;> rfl
  have hx_eq : Sum.elim (fun j ↦ x t (Sum.inl j)) (fun k ↦ x t (Sum.inr k)) = x t := by
    ext u; rcases u with j | k <;> rfl
  rw [helim, linearStateRhs_eq_stateMatrix_add_forcing, hx_eq]; exact hderiv t

/-- Uniqueness of solutions to the adaptive linearized inertial network ODE on any closed interval
`[a, b]` containing `t₀`. -/
theorem isInertialLinearODESolution_unique_Icc (G : GasNetwork Vs Vw E)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (μ : ℝ → E → ℝ) (s : ℝ → Vs → ℝ) (w : ℝ → Vw → ℝ)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    {ρ₁ ρ₂ : ℝ → Vw → ℝ} {φ₁ φ₂ : ℝ → E → ℝ}
    (h₁ : G.IsInertialLinearODESolution ρBar φBar μBar sBar ρ₁ φ₁ μ s w (Set.Icc a b))
    (h₂ : G.IsInertialLinearODESolution ρBar φBar μBar sBar ρ₂ φ₂ μ s w (Set.Icc a b))
    (hinit : ρ₁ t₀ = ρ₂ t₀ ∧ φ₁ t₀ = φ₂ t₀) :
    ∀ t ∈ Set.Icc a b, ρ₁ t = ρ₂ t ∧ φ₁ t = φ₂ t := by
  let A := G.stateMatrix ρBar φBar μBar
  let d : ℝ → Vw ⊕ E → ℝ := fun τ ↦ Sum.elim (ρ₁ τ) (φ₁ τ) - Sum.elim (ρ₂ τ) (φ₂ τ)
  let g : ℝ → Vw ⊕ E → ℝ := fun τ ↦ NormedSpace.exp ((-τ) • A) *ᵥ d τ
  have hg_deriv : ∀ τ ∈ Set.Icc a b, HasDerivAt g 0 τ := fun τ hτ ↦ by
    have hd : HasDerivAt d (A *ᵥ d τ) τ := by
      have hsub := (h₁ τ hτ).sub (h₂ τ hτ)
      rw [linearStateRhs_eq_stateMatrix_add_forcing, linearStateRhs_eq_stateMatrix_add_forcing]
        at hsub
      have hrhs : A *ᵥ Sum.elim (ρ₁ τ) (φ₁ τ) + linearForcing G ρBar φBar μBar sBar μ s w τ -
          (A *ᵥ Sum.elim (ρ₂ τ) (φ₂ τ) + linearForcing G ρBar φBar μBar sBar μ s w τ) =
          A *ᵥ d τ := by simp only [d, Matrix.mulVec_sub]; abel
      rwa [hrhs] at hsub
    simpa only [sub_self, Matrix.mulVec_zero] using hasDerivAt_exp_neg_smul_mulVec A hd
  intro t ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ hg_deriv τ (Set.uIcc_subset_Icc ht₀ ht hτ)) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hg0 : g t₀ = 0 := by simp [g, d, hinit.1, hinit.2]
  have hgt : g t = 0 := by have := sub_eq_zero.mp hftc.symm; rwa [hg0] at this
  have hdt : d t = 0 := by
    simpa only [g, Matrix.mulVec_mulVec, ← Matrix.exp_add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, Matrix.one_mulVec, Matrix.mulVec_zero] using
      congrArg (NormedSpace.exp (t • A) *ᵥ ·) hgt
  have heq : Sum.elim (ρ₁ t) (φ₁ t) = Sum.elim (ρ₂ t) (φ₂ t) := sub_eq_zero.mp hdt
  exact ⟨funext fun j ↦ congr_fun heq (Sum.inl j), funext fun k ↦ congr_fun heq (Sum.inr k)⟩

/-- Global existence and uniqueness of a solution to the adaptive linearized inertial network ODE
on `ℝ` for continuous control and boundary profiles. -/
theorem existsUnique_isInertialLinearODESolution (G : GasNetwork Vs Vw E)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    {μ : ℝ → E → ℝ} {s : ℝ → Vs → ℝ} {w : ℝ → Vw → ℝ}
    (hμ : Continuous μ) (hs : Continuous s) (hw : Continuous w)
    (t₀ : ℝ) (ρ₀ : Vw → ℝ) (φ₀ : E → ℝ) :
    ∃! p : (ℝ → Vw → ℝ) × (ℝ → E → ℝ),
      p.1 t₀ = ρ₀ ∧ p.2 t₀ = φ₀ ∧
      G.IsInertialLinearODESolution ρBar φBar μBar sBar p.1 p.2 μ s w Set.univ := by
  obtain ⟨ρ, φ, hρ₀, hφ₀, hsol⟩ :=
    G.exists_isInertialLinearODESolution ρBar φBar μBar sBar hμ hs hw t₀ ρ₀ φ₀
  refine ⟨(ρ, φ), ⟨hρ₀, hφ₀, hsol⟩, fun ⟨ρ', φ'⟩ ⟨hρ'₀, hφ'₀, hsol'⟩ ↦ ?_⟩
  have hpt : ∀ t : ℝ, ρ' t = ρ t ∧ φ' t = φ t := fun t ↦
    G.isInertialLinearODESolution_unique_Icc ρBar φBar μBar sBar μ s w
      (a := min t₀ t) (b := max t₀ t) ⟨min_le_left _ _, le_max_left _ _⟩
      (fun τ _ ↦ hsol' τ trivial) (fun τ _ ↦ hsol τ trivial)
      ⟨hρ'₀.trans hρ₀.symm, hφ'₀.trans hφ₀.symm⟩ t ⟨min_le_right _ _, le_max_right _ _⟩
  exact Prod.ext (funext fun t ↦ (hpt t).1) (funext fun t ↦ (hpt t).2)

end LinearODEExistence

/-! ### Part 2: Local Existence and Uniqueness for the Nonlinear Inertial Network ODE -/

section NonlinearODEExistence

variable {Vs Vw E : Type*} [Fintype Vs] [Fintype Vw] [DecidableEq Vw] [Fintype E] [DecidableEq E]

private lemma abs_mul_abs_sub_le (a b : ℝ) : abs (a * |a| - b * |b|) ≤ (|a| + |b|) * |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, show a * a - b * b = (a + b) * (a - b) by ring,
      abs_mul, abs_of_nonneg (by linarith)]
  · rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonneg (by nlinarith : 0 ≤ a * a - b * (-b)),
      abs_of_nonneg (by linarith : 0 ≤ a - b)]; nlinarith
  · rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos (by nlinarith : a * (-a) - b * b ≤ 0),
      abs_of_nonpos (by linarith : a - b ≤ 0)]; nlinarith
  · rw [abs_of_nonpos ha, abs_of_nonpos hb,
      show a * (-a) - b * (-b) = (-a + -b) * (a - b) by ring, abs_mul, abs_of_nonneg (by linarith)]

private lemma abs_signed_sq_div_sub_le {a b r₁ r₂ δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R) (hr₁ : δ ≤ r₁) (hr₂ : δ ≤ r₂) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    abs (a * |a| / r₁ - b * |b| / r₂) ≤
      (2 * R / δ) * |a - b| + (R ^ 2 / δ ^ 2) * |r₁ - r₂| := by
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hδ hr₁
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hδ hr₂
  have hsplit : a * |a| / r₁ - b * |b| / r₂ =
      (a * |a| - b * |b|) / r₁ + b * |b| * (r₂ - r₁) / (r₁ * r₂) := by
    have h1 : r₁ ≠ 0 := hr₁_pos.ne'; have h2 : r₂ ≠ 0 := hr₂_pos.ne'; field_simp; ring
  rw [hsplit]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hr₁_pos]
    have hnum : (|a| + |b|) * |a - b| ≤ 2 * R * |a - b| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    exact ((div_le_div_of_nonneg_right (abs_mul_abs_sub_le a b) hr₁_pos.le).trans
      (div_le_div₀ (by positivity) hnum hδ hr₁)).trans_eq (by ring)
  · rw [abs_div, abs_mul, abs_mul, abs_abs, abs_of_pos (mul_pos hr₁_pos hr₂_pos), abs_sub_comm]
    have hbb : |b| * |b| ≤ R ^ 2 := by rw [sq]; exact mul_le_mul hb hb (abs_nonneg b) hR
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hbb (abs_nonneg _))
      (sq_pos_of_pos hδ) (by rw [sq]; exact mul_le_mul hr₁ hr₂ hδ.le hr₁_pos.le)).trans_eq
      (by ring)

private noncomputable def nonlinearVecField (G : GasNetwork Vs Vw E)
    (μ : ℝ → E → ℝ) (s : ℝ → Vs → ℝ) (w : ℝ → Vw → ℝ) (t : ℝ) (x : Vw ⊕ E → ℝ) : Vw ⊕ E → ℝ :=
  G.nonlinearStateRhs (fun j ↦ x (Sum.inl j)) (fun k ↦ x (Sum.inr k)) (μ t) (s t) (w t)

private lemma continuous_nonlinearVecField_time (G : GasNetwork Vs Vw E)
    {μ : ℝ → E → ℝ} {s : ℝ → Vs → ℝ} {w : ℝ → Vw → ℝ}
    (hμ : Continuous μ) (hs : Continuous s) (hw : Continuous w) (x : Vw ⊕ E → ℝ) :
    Continuous (fun t ↦ nonlinearVecField G μ s w t x) := by
  let φ : E → ℝ := fun k ↦ x (Sum.inr k)
  have h1 : Continuous (fun t ↦
      G.massMatrix⁻¹ *ᵥ ((G.signedIncidenceᵀ * G.areaMatrix) *ᵥ φ - w t)) :=
    continuous_const_mulVec G.massMatrix⁻¹ (continuous_const.sub hw)
  refine continuous_pi fun u ↦ ?_
  rcases u with j | k
  · exact (continuous_apply j).comp h1
  · have hfun : (fun t ↦ nonlinearVecField G μ s w t x (Sum.inr k)) = fun t ↦
        -(G.soundSpeed ^ 2) * (x (Sum.inl (G.dstWithdrawal k)) -
          μ t k * Sum.elim (s t) (fun j ↦ x (Sum.inl j)) (G.src k)) / G.length k -
        (G.friction k / (2 * G.diameter k)) *
          (x (Sum.inr k) * |x (Sum.inr k)| / x (Sum.inl (G.dstWithdrawal k))) := by
      ext t; exact G.nonlinearFluxRhs_apply _ _ (μ t) (s t) k
    rw [hfun]
    have hsrc : Continuous (fun t ↦ Sum.elim (s t) (fun j ↦ x (Sum.inl j)) (G.src k)) := by
      rcases hsk : G.src k with i | _
      · simp only [Sum.elim_inl]; exact (continuous_apply i).comp hs
      · simp only [Sum.elim_inr]; exact continuous_const
    exact ((continuous_const.mul
      (continuous_const.sub (((continuous_apply k).comp hμ).mul hsrc))).div_const _).sub
      continuous_const

private lemma lipschitzOnWith_nonlinearVecField_box (G : GasNetwork Vs Vw E)
    (μ : ℝ → E → ℝ) (s : ℝ → Vs → ℝ) (w : ℝ → Vw → ℝ)
    {δ R Mμ : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (hMμ : 0 ≤ Mμ) :
    ∃ K : ℝ≥0, ∀ t : ℝ, ‖μ t‖ ≤ Mμ →
      LipschitzOnWith K (nonlinearVecField G μ s w t)
        {x : Vw ⊕ E → ℝ | (∀ j : Vw, δ ≤ x (Sum.inl j)) ∧ (∀ k : E, |x (Sum.inr k)| ≤ R)} := by
  open scoped Matrix.Norms.Operator in
  let M₁ : Matrix Vw E ℝ := G.massMatrix⁻¹ * (G.signedIncidenceᵀ * G.areaMatrix)
  let cEdge : E → ℝ := fun k ↦ (G.soundSpeed ^ 2 / G.length k) * (1 + Mμ) +
    (G.friction k / (2 * G.diameter k)) * (2 * R / δ + R ^ 2 / δ ^ 2)
  have hcEdge_nonneg : ∀ k : E, 0 ≤ cEdge k := fun k ↦ by
    have := G.length_pos k; have := G.friction_pos k; have := G.diameter_pos k
    dsimp only [cEdge]; positivity
  let Kval : ℝ := ‖M₁‖ + ∑ k : E, cEdge k
  have hKval : 0 ≤ Kval := add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun k _ ↦ hcEdge_nonneg k)
  refine ⟨⟨Kval, hKval⟩, fun t hμt ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖nonlinearVecField G μ s w t x - nonlinearVecField G μ s w t y‖ ≤ Kval * ‖x - y‖
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hKval (norm_nonneg _))).mpr fun u ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  rcases u with j | k
  · have hdiff : nonlinearVecField G μ s w t x (Sum.inl j) -
        nonlinearVecField G μ s w t y (Sum.inl j) =
        (M₁ *ᵥ (fun k ↦ x (Sum.inr k) - y (Sum.inr k))) j := by
      simp only [nonlinearVecField, nonlinearStateRhs_inl, nonlinearDensityRhs_def, M₁]
      rw [← Pi.sub_apply, ← Matrix.mulVec_sub, sub_sub_sub_cancel_right, ← Matrix.mulVec_sub,
        Matrix.mulVec_mulVec]; rfl
    rw [hdiff]
    have hnorm_φ : ‖(fun k : E ↦ x (Sum.inr k) - y (Sum.inr k))‖ ≤ ‖x - y‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k ↦ by
        simpa [Pi.sub_apply] using norm_le_pi_norm (x - y) (Sum.inr k)
    have h0 : |(M₁ *ᵥ (fun k ↦ x (Sum.inr k) - y (Sum.inr k))) j| ≤
        ‖M₁ *ᵥ (fun k ↦ x (Sum.inr k) - y (Sum.inr k))‖ := by
      simpa only [Real.norm_eq_abs] using
        norm_le_pi_norm (M₁ *ᵥ (fun k ↦ x (Sum.inr k) - y (Sum.inr k))) j
    exact (h0.trans ((Matrix.linfty_opNorm_mulVec _ _).trans
        (mul_le_mul_of_nonneg_left hnorm_φ (norm_nonneg _)))).trans
      (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ hcEdge_nonneg k)) (norm_nonneg _))
  · simp only [nonlinearVecField, nonlinearStateRhs_inr, nonlinearFluxRhs_apply]
    set j := G.dstWithdrawal k
    set sx := Sum.elim (s t) (fun j' ↦ x (Sum.inl j')) (G.src k)
    set sy := Sum.elim (s t) (fun j' ↦ y (Sum.inl j')) (G.src k)
    rw [show (-(G.soundSpeed ^ 2) * (x (Sum.inl j) - μ t k * sx) / G.length k -
          G.friction k / (2 * G.diameter k) * (x (Sum.inr k) * |x (Sum.inr k)| / x (Sum.inl j))) -
        (-(G.soundSpeed ^ 2) * (y (Sum.inl j) - μ t k * sy) / G.length k -
          G.friction k / (2 * G.diameter k) * (y (Sum.inr k) * |y (Sum.inr k)| / y (Sum.inl j))) =
        -(G.soundSpeed ^ 2 / G.length k) * ((x (Sum.inl j) - y (Sum.inl j)) - μ t k * (sx - sy)) -
          (G.friction k / (2 * G.diameter k)) *
            (x (Sum.inr k) * |x (Sum.inr k)| / x (Sum.inl j) -
              y (Sum.inr k) * |y (Sum.inr k)| / y (Sum.inl j)) by ring]
    have hsrc_le : |sx - sy| ≤ ‖x - y‖ := by
      dsimp only [sx, sy]; rcases G.src k with _ | j'
      · simp [norm_nonneg]
      · simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) (Sum.inl j')
    have hdst_le : |x (Sum.inl j) - y (Sum.inl j)| ≤ ‖x - y‖ := by
      simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) (Sum.inl j)
    have hφ_le : |x (Sum.inr k) - y (Sum.inr k)| ≤ ‖x - y‖ := by
      simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) (Sum.inr k)
    have hμk_le : |μ t k| ≤ Mμ :=
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (μ t) k : |μ t k| ≤ ‖μ t‖).trans hμt
    have hc1 : 0 ≤ G.soundSpeed ^ 2 / G.length k := div_nonneg (sq_nonneg _) (G.length_pos k).le
    have hc2 : 0 ≤ G.friction k / (2 * G.diameter k) :=
      div_nonneg (G.friction_pos k).le (mul_pos two_pos (G.diameter_pos k)).le
    have hpart1 : abs (-(G.soundSpeed ^ 2 / G.length k) *
          ((x (Sum.inl j) - y (Sum.inl j)) - μ t k * (sx - sy))) ≤
        (G.soundSpeed ^ 2 / G.length k) * (1 + Mμ) * ‖x - y‖ := by
      rw [abs_mul, abs_neg, abs_of_nonneg hc1, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc1
      have h1 : |(x (Sum.inl j) - y (Sum.inl j)) - μ t k * (sx - sy)| ≤
          |x (Sum.inl j) - y (Sum.inl j)| + |μ t k| * |sx - sy| := by
        rw [← abs_mul]; exact abs_sub (x (Sum.inl j) - y (Sum.inl j)) _
      have h2 := add_le_add hdst_le (mul_le_mul hμk_le hsrc_le (abs_nonneg _) hMμ)
      linarith
    have hpart2 : abs ((G.friction k / (2 * G.diameter k)) *
          (x (Sum.inr k) * |x (Sum.inr k)| / x (Sum.inl j) -
            y (Sum.inr k) * |y (Sum.inr k)| / y (Sum.inl j))) ≤
        (G.friction k / (2 * G.diameter k)) * (2 * R / δ + R ^ 2 / δ ^ 2) * ‖x - y‖ := by
      rw [abs_mul, abs_of_nonneg hc2, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc2
      exact ((abs_signed_sq_div_sub_le hδ hR (hx.1 j) (hy.1 j) (hx.2 k) (hy.2 k)).trans
        (add_le_add (mul_le_mul_of_nonneg_left hφ_le (by positivity))
          (mul_le_mul_of_nonneg_left hdst_le (by positivity)))).trans_eq (by ring)
    have hsingle : cEdge k ≤ Kval :=
      (Finset.single_le_sum (fun k' _ ↦ hcEdge_nonneg k') (Finset.mem_univ k)).trans
        (le_add_of_nonneg_left (norm_nonneg _))
    exact ((abs_sub _ _).trans (add_le_add hpart1 hpart2)).trans
      ((show (G.soundSpeed ^ 2 / G.length k) * (1 + Mμ) * ‖x - y‖ +
          (G.friction k / (2 * G.diameter k)) * (2 * R / δ + R ^ 2 / δ ^ 2) * ‖x - y‖ =
          cEdge k * ‖x - y‖ by dsimp only [cEdge]; ring).symm ▸
        mul_le_mul_of_nonneg_right hsingle (norm_nonneg _))

private lemma exists_half_pos_bound {ι : Type*} [Finite ι]
    {ρ₀ : ι → ℝ} (hρ₀ : ∀ j : ι, 0 < ρ₀ j) :
    ∃ δ₀ : ℝ≥0, 0 < (δ₀ : ℝ) ∧ ∀ j : ι, 2 * (δ₀ : ℝ) ≤ ρ₀ j := by
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · let m : ℝ := Finset.univ.inf' hne ρ₀
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hρ₀ j
    refine ⟨⟨m / 2, (half_pos hm_pos).le⟩, half_pos hm_pos, fun j ↦ ?_⟩
    change 2 * (m / 2) ≤ ρ₀ j; linarith [Finset.inf'_le ρ₀ (Finset.mem_univ j)]
  · exact ⟨1, zero_lt_one, fun j ↦ False.elim (hne ⟨j, Finset.mem_univ j⟩)⟩

private lemma closedBall_subset_nonlinearBox {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {ρ₀ : ι₁ → ℝ} {φ₀ : ι₂ → ℝ} {δ₀ : ℝ≥0} (hδ₀_le : ∀ j : ι₁, 2 * (δ₀ : ℝ) ≤ ρ₀ j) :
    Metric.closedBall (Sum.elim ρ₀ φ₀) (δ₀ : ℝ) ⊆
      {x : ι₁ ⊕ ι₂ → ℝ | (∀ j : ι₁, (δ₀ : ℝ) ≤ x (Sum.inl j)) ∧
        (∀ k : ι₂, |x (Sum.inr k)| ≤ ‖Sum.elim ρ₀ φ₀‖ + (δ₀ : ℝ))} := by
  intro x hx; rw [Metric.mem_closedBall, dist_eq_norm] at hx
  refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
  · have hj : |x (Sum.inl j) - ρ₀ j| ≤ δ₀ := by
      simpa [Pi.sub_apply, Real.norm_eq_abs] using
        (norm_le_pi_norm (x - Sum.elim ρ₀ φ₀) (Sum.inl j)).trans hx
    linarith [(abs_sub_le_iff.mp hj).2, hδ₀_le j]
  · have hk : |x (Sum.inr k) - φ₀ k| ≤ δ₀ := by
      simpa [Pi.sub_apply, Real.norm_eq_abs] using
        (norm_le_pi_norm (x - Sum.elim ρ₀ φ₀) (Sum.inr k)).trans hx
    have hφk : |φ₀ k| ≤ ‖Sum.elim ρ₀ φ₀‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (Sum.elim ρ₀ φ₀) (Sum.inr k)
    exact abs_le.mpr ⟨by linarith [(abs_sub_le_iff.mp hk).2, (abs_le.mp hφk).1],
      by linarith [(abs_sub_le_iff.mp hk).1, (abs_le.mp hφk).2]⟩

private lemma exists_isPicardLindelof_nonlinearVecField (G : GasNetwork Vs Vw E)
    {μ : ℝ → E → ℝ} {s : ℝ → Vs → ℝ} {w : ℝ → Vw → ℝ}
    (hμ : Continuous μ) (hs : Continuous s) (hw : Continuous w)
    (t₀ : ℝ) {ρ₀ : Vw → ℝ} (hρ₀ : ∀ j : Vw, 0 < ρ₀ j) (φ₀ : E → ℝ) :
    ∃ (δ₀ L K : ℝ≥0) (ε : ℝ) (hε : 0 < ε),
      (∀ x ∈ Metric.closedBall (Sum.elim ρ₀ φ₀) (δ₀ : ℝ), ∀ j : Vw, 0 < x (Sum.inl j)) ∧
      IsPicardLindelof (nonlinearVecField G μ s w)
        (⟨t₀, ⟨by linarith, by linarith⟩⟩ : Set.Icc (t₀ - ε) (t₀ + ε))
        (Sum.elim ρ₀ φ₀) δ₀ 0 L K := by
  let x₀ : Vw ⊕ E → ℝ := Sum.elim ρ₀ φ₀
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ := exists_half_pos_bound hρ₀
  have hball_sub := closedBall_subset_nonlinearBox (φ₀ := φ₀) hδ₀_le
  have hball_pos : ∀ x ∈ Metric.closedBall x₀ (δ₀ : ℝ), ∀ j : Vw, 0 < x (Sum.inl j) :=
    fun x hx j ↦ lt_of_lt_of_le hδ₀_pos ((hball_sub hx).1 j)
  let I₁ : Set ℝ := Set.Icc (t₀ - 1) (t₀ + 1)
  obtain ⟨Cμ, hCμ⟩ := isCompact_Icc.exists_bound_of_continuousOn (hμ.continuousOn (s := I₁))
  obtain ⟨K, hK⟩ := lipschitzOnWith_nonlinearVecField_box G μ s w hδ₀_pos
    (add_nonneg (norm_nonneg x₀) δ₀.coe_nonneg) (le_max_right Cμ 0)
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_nonlinearVecField_time G hμ hs hw x₀).continuousOn (s := I₁))
  let L : ℝ≥0 := ⟨(K : ℝ) * (δ₀ : ℝ) + max C₀ 0, by positivity⟩
  let ε : ℝ := min 1 ((δ₀ : ℝ) / ((L : ℝ) + 1))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ₀_pos (by positivity))
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hIε_sub : Set.Icc (t₀ - ε) (t₀ + ε) ⊆ I₁ :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hlip : ∀ t ∈ Set.Icc (t₀ - ε) (t₀ + ε),
      LipschitzOnWith K (nonlinearVecField G μ s w t) (Metric.closedBall x₀ (δ₀ : ℝ)) :=
    fun t ht ↦ (hK t ((hCμ t (hIε_sub ht)).trans (le_max_left _ _))).mono hball_sub
  refine ⟨δ₀, L, K, ε, hε_pos, hball_pos,
    { lipschitzOnWith := hlip
      continuousOn := fun x _ ↦ (continuous_nonlinearVecField_time G hμ hs hw x).continuousOn
      norm_le := fun t ht x hx ↦ by
        have hdist : ‖nonlinearVecField G μ s w t x - nonlinearVecField G μ s w t x₀‖ ≤
            (K : ℝ) * ‖x - x₀‖ := by
          simpa only [dist_eq_norm] using
            (hlip t ht).dist_le_mul x hx x₀ (Metric.mem_closedBall_self δ₀.coe_nonneg)
        have hx_le : ‖x - x₀‖ ≤ (δ₀ : ℝ) := by rwa [Metric.mem_closedBall, dist_eq_norm] at hx
        exact (norm_le_norm_sub_add _ _).trans ((add_le_add hdist ((hC₀ t (hIε_sub ht)).trans
          (le_max_left _ _))).trans (add_le_add (mul_le_mul_of_nonneg_left hx_le K.coe_nonneg)
            le_rfl))
      mul_max_le := by
        have hmax : max (t₀ + ε - t₀) (t₀ - (t₀ - ε)) = ε := by
          have h1 : t₀ + ε - t₀ = ε := by ring
          have h2 : t₀ - (t₀ - ε) = ε := by ring
          simp [h1, h2]
        rw [hmax, NNReal.coe_zero, sub_zero]
        have hL1 : 0 < (L : ℝ) + 1 := by positivity
        exact ((mul_le_mul_of_nonneg_left (min_le_right _ _) L.coe_nonneg).trans
          (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg δ₀.coe_nonneg hL1.le))).trans_eq
          (mul_div_cancel₀ _ hL1.ne') }⟩

/-- Local existence of a positive-density solution to the nonlinear inertial pipeline-network ODE
on an open interval `(t₀ - ε, t₀ + ε)` around `t₀`. -/
theorem exists_isInertialNonlinearODESolution_local (G : GasNetwork Vs Vw E)
    {μ : ℝ → E → ℝ} {s : ℝ → Vs → ℝ} {w : ℝ → Vw → ℝ}
    (hμ : Continuous μ) (hs : Continuous s) (hw : Continuous w)
    (t₀ : ℝ) {ρ₀ : Vw → ℝ} (hρ₀ : ∀ j : Vw, 0 < ρ₀ j) (φ₀ : E → ℝ) :
    ∃ ε > (0 : ℝ), ∃ (ρ : ℝ → Vw → ℝ) (φ : ℝ → E → ℝ),
      ρ t₀ = ρ₀ ∧ φ t₀ = φ₀ ∧
      G.IsInertialNonlinearODESolution ρ φ μ s w (Set.Ioo (t₀ - ε) (t₀ + ε)) := by
  obtain ⟨δ₀, L, K, ε, hε_pos, hball_pos, hPL⟩ :=
    exists_isPicardLindelof_nonlinearVecField G hμ hs hw t₀ hρ₀ φ₀
  have ht₀_mem : t₀ ∈ Set.Icc (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (Metric.mem_closedBall_self le_rfl)
  have h0 : α.compProj t₀ = Sum.elim ρ₀ φ₀ := by
    rw [ODE.FunSpace.compProj_val (t := ⟨t₀, ht₀_mem⟩), ← hα, ODE.FunSpace.next_apply₀]
  refine ⟨ε, hε_pos, fun t j ↦ α.compProj t (Sum.inl j), fun t k ↦ α.compProj t (Sum.inr k),
    funext fun j ↦ congr_fun h0 (Sum.inl j), funext fun k ↦ congr_fun h0 (Sum.inr k),
    fun t ht ↦ ?_⟩
  have ht_icc : t ∈ Set.Icc (t₀ - ε) (t₀ + ε) := Set.Ioo_subset_Icc_self ht
  refine ⟨fun j ↦ hball_pos _ (α.compProj_mem_closedBall hPL.mul_max_le) j, ?_⟩
  have hderiv_within :
      HasDerivWithinAt α.compProj (nonlinearVecField G μ s w t (α.compProj t))
        (Set.Icc (t₀ - ε) (t₀ + ε)) t := by
    refine (ODE.hasDerivWithinAt_picard_Icc ht₀_mem hPL.continuousOn_uncurry
      α.continuous_compProj.continuousOn
      (fun _ _ ↦ α.compProj_mem_closedBall hPL.mul_max_le) (Sum.elim ρ₀ φ₀) ht_icc).congr_of_mem
      ?_ ht_icc
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  have helim : (fun τ ↦ Sum.elim (fun j ↦ α.compProj τ (Sum.inl j))
      (fun k ↦ α.compProj τ (Sum.inr k))) = α.compProj := by
    ext τ u; rcases u with j | k <;> rfl
  rw [helim]; exact hderiv_within.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Local existence of a positive-density solution to the nonlinear inertial pipeline-network ODE
on a forward closed interval `[t₀, t₀ + T]` with `T > 0`. -/
theorem exists_isInertialNonlinearODESolution_Icc (G : GasNetwork Vs Vw E)
    {μ : ℝ → E → ℝ} {s : ℝ → Vs → ℝ} {w : ℝ → Vw → ℝ}
    (hμ : Continuous μ) (hs : Continuous s) (hw : Continuous w)
    (t₀ : ℝ) {ρ₀ : Vw → ℝ} (hρ₀ : ∀ j : Vw, 0 < ρ₀ j) (φ₀ : E → ℝ) :
    ∃ T > (0 : ℝ), ∃ (ρ : ℝ → Vw → ℝ) (φ : ℝ → E → ℝ),
      ρ t₀ = ρ₀ ∧ φ t₀ = φ₀ ∧
      G.IsInertialNonlinearODESolution ρ φ μ s w (Set.Icc t₀ (t₀ + T)) := by
  obtain ⟨ε, hε, ρ, φ, hρ, hφ, hsol⟩ :=
    G.exists_isInertialNonlinearODESolution_local hμ hs hw t₀ hρ₀ φ₀
  refine ⟨ε / 2, half_pos hε, ρ, φ, hρ, hφ,
    fun t ht ↦ hsol t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

/-- Uniqueness of solutions to the nonlinear inertial pipeline-network ODE on a compact interval
`[a, b]` containing `t₀` whenever the compressor ratio profile `μ` is continuous on `[a, b]`. -/
theorem isInertialNonlinearODESolution_unique_Icc (G : GasNetwork Vs Vw E)
    {μ : ℝ → E → ℝ} {s : ℝ → Vs → ℝ} {w : ℝ → Vw → ℝ}
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) (hμ : ContinuousOn μ (Set.Icc a b))
    {ρ₁ ρ₂ : ℝ → Vw → ℝ} {φ₁ φ₂ : ℝ → E → ℝ}
    (h₁ : G.IsInertialNonlinearODESolution ρ₁ φ₁ μ s w (Set.Icc a b))
    (h₂ : G.IsInertialNonlinearODESolution ρ₂ φ₂ μ s w (Set.Icc a b))
    (hinit : ρ₁ t₀ = ρ₂ t₀ ∧ φ₁ t₀ = φ₂ t₀) :
    ∀ t ∈ Set.Icc a b, ρ₁ t = ρ₂ t ∧ φ₁ t = φ₂ t := by
  let x₁ : ℝ → Vw ⊕ E → ℝ := fun t ↦ Sum.elim (ρ₁ t) (φ₁ t)
  let x₂ : ℝ → Vw ⊕ E → ℝ := fun t ↦ Sum.elim (ρ₂ t) (φ₂ t)
  have hx₁_cont : ContinuousOn x₁ (Set.Icc a b) := fun t ht ↦
    (h₁ t ht).2.continuousAt.continuousWithinAt
  have hx₂_cont : ContinuousOn x₂ (Set.Icc a b) := fun t ht ↦
    (h₂ t ht).2.continuousAt.continuousWithinAt
  obtain ⟨Cμ, hCμ⟩ := isCompact_Icc.exists_bound_of_continuousOn hμ
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hx₁_cont
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hx₂_cont
  let R : ℝ := max (max R₁ R₂) 0
  obtain ⟨δ, hδ_pos, hδ₁, hδ₂⟩ :
      ∃ δ : ℝ, 0 < δ ∧ (∀ t ∈ Set.Icc a b, ∀ j : Vw, δ ≤ ρ₁ t j) ∧
        (∀ t ∈ Set.Icc a b, ∀ j : Vw, δ ≤ ρ₂ t j) := by
    by_cases hne : (Finset.univ : Finset Vw).Nonempty
    · have hex : ∀ j : Vw, ∃ d > (0 : ℝ), ∀ t ∈ Set.Icc a b, d ≤ ρ₁ t j ∧ d ≤ ρ₂ t j := by
        intro j
        have h1j := (continuous_apply (Sum.inl j)).comp_continuousOn hx₁_cont
        have h2j := (continuous_apply (Sum.inl j)).comp_continuousOn hx₂_cont
        have hmin_eq : (fun t ↦ min (ρ₁ t j) (ρ₂ t j)) =
            fun t ↦ (ρ₁ t j + ρ₂ t j - |ρ₁ t j - ρ₂ t j|) / 2 := by
          ext t; rcases le_total (ρ₁ t j) (ρ₂ t j) with hle | hle
          · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
          · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
        have hmin_cont : ContinuousOn (fun t ↦ min (ρ₁ t j) (ρ₂ t j)) (Set.Icc a b) := by
          rw [hmin_eq]; exact ((h1j.add h2j).sub (h1j.sub h2j).abs).div_const 2
        obtain ⟨t_min, ht_min, hle_min⟩ := isCompact_Icc.exists_isMinOn ⟨t₀, ht₀⟩ hmin_cont
        exact ⟨min (ρ₁ t_min j) (ρ₂ t_min j),
          lt_min ((h₁ t_min ht_min).1 j) ((h₂ t_min ht_min).1 j),
          fun t ht ↦ ⟨(hle_min ht).trans (min_le_left _ _), (hle_min ht).trans (min_le_right _ _)⟩⟩
      choose d hd_pos hd_le using hex
      exact ⟨Finset.univ.inf' hne d, (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hd_pos j,
        fun t ht j ↦ (Finset.inf'_le d (Finset.mem_univ j)).trans (hd_le j t ht).1,
        fun t ht j ↦ (Finset.inf'_le d (Finset.mem_univ j)).trans (hd_le j t ht).2⟩
    · exact ⟨1, zero_lt_one, fun _ _ j ↦ False.elim (hne ⟨j, Finset.mem_univ j⟩),
        fun _ _ j ↦ False.elim (hne ⟨j, Finset.mem_univ j⟩)⟩
  obtain ⟨K, hK⟩ :=
    lipschitzOnWith_nonlinearVecField_box G μ s w hδ_pos (le_max_right _ _) (le_max_right _ _)
  let S : Set (Vw ⊕ E → ℝ) :=
    {x | (∀ j : Vw, δ ≤ x (Sum.inl j)) ∧ (∀ k : E, |x (Sum.inr k)| ≤ R)}
  have hx₁_mem : ∀ t ∈ Set.Icc a b, x₁ t ∈ S := fun t ht ↦ ⟨fun j ↦ hδ₁ t ht j, fun k ↦
    ((by simpa [x₁, Real.norm_eq_abs] using norm_le_pi_norm (x₁ t) (Sum.inr k) :
      |φ₁ t k| ≤ ‖x₁ t‖).trans (hR₁ t ht)).trans ((le_max_left R₁ R₂).trans (le_max_left _ 0))⟩
  have hx₂_mem : ∀ t ∈ Set.Icc a b, x₂ t ∈ S := fun t ht ↦ ⟨fun j ↦ hδ₂ t ht j, fun k ↦
    ((by simpa [x₂, Real.norm_eq_abs] using norm_le_pi_norm (x₂ t) (Sum.inr k) :
      |φ₂ t k| ≤ ‖x₂ t‖).trans (hR₂ t ht)).trans ((le_max_right R₁ R₂).trans (le_max_left _ 0))⟩
  have hinit_x : x₁ t₀ = x₂ t₀ := by simp [x₁, x₂, hinit.1, hinit.2]
  have hright := ODE_solution_unique_of_mem_Icc_right (v := nonlinearVecField G μ s w)
    (s := fun _ ↦ S) (K := K)
    (fun t ht ↦ hK t ((hCμ t ⟨ht₀.1.trans ht.1, ht.2.le⟩).trans (le_max_left _ _)))
    (hx₁_cont.mono (Set.Icc_subset_Icc_left ht₀.1))
    (fun t ht ↦ (h₁ t ⟨ht₀.1.trans ht.1, ht.2.le⟩).2.hasDerivWithinAt)
    (fun t ht ↦ hx₁_mem t ⟨ht₀.1.trans ht.1, ht.2.le⟩)
    (hx₂_cont.mono (Set.Icc_subset_Icc_left ht₀.1))
    (fun t ht ↦ (h₂ t ⟨ht₀.1.trans ht.1, ht.2.le⟩).2.hasDerivWithinAt)
    (fun t ht ↦ hx₂_mem t ⟨ht₀.1.trans ht.1, ht.2.le⟩) hinit_x
  have hleft := ODE_solution_unique_of_mem_Icc_left (v := nonlinearVecField G μ s w)
    (s := fun _ ↦ S) (K := K)
    (fun t ht ↦ hK t ((hCμ t ⟨ht.1.le, ht.2.trans ht₀.2⟩).trans (le_max_left _ _)))
    (hx₁_cont.mono (Set.Icc_subset_Icc_right ht₀.2))
    (fun t ht ↦ (h₁ t ⟨ht.1.le, ht.2.trans ht₀.2⟩).2.hasDerivWithinAt)
    (fun t ht ↦ hx₁_mem t ⟨ht.1.le, ht.2.trans ht₀.2⟩)
    (hx₂_cont.mono (Set.Icc_subset_Icc_right ht₀.2))
    (fun t ht ↦ (h₂ t ⟨ht.1.le, ht.2.trans ht₀.2⟩).2.hasDerivWithinAt)
    (fun t ht ↦ hx₂_mem t ⟨ht.1.le, ht.2.trans ht₀.2⟩) hinit_x
  intro t ht
  have hxt : x₁ t = x₂ t :=
    (le_total t t₀).elim (fun hle ↦ hleft ⟨ht.1, hle⟩) (fun hle ↦ hright ⟨hle, ht.2⟩)
  exact ⟨funext fun j ↦ congr_fun hxt (Sum.inl j), funext fun k ↦ congr_fun hxt (Sum.inr k)⟩

end NonlinearODEExistence

/-! ### Part 3: General Arbitrary-Network IVP Instantiations of Theorems 2 & 3 -/

section IVPErrorBounds

variable {Vs Vw E : Type*} [Fintype Vs] [Fintype Vw] [DecidableEq Vw] [Fintype E] [DecidableEq E]

private lemma exists_ivp_solutions_within_envelope (G : GasNetwork Vs Vw E)
    {ρBar : Vw → ℝ} (hρBar : ∀ j : Vw, 0 < ρBar j)
    {φBar : E → ℝ} (μBar : E → ℝ) (sBar : Vs → ℝ) {w : ℝ → Vw → ℝ} (hw : Continuous w)
    {γ : ℝ → ℝ} (hγ_cont : Continuous γ) (hγ0_lt : γ 0 < 1)
    {ρ₀ : Vw → ℝ} {φ₀ : E → ℝ}
    (hρ₀ : ∀ j : Vw, |ρ₀ j - ρBar j| < γ 0 * ρBar j)
    (hφ₀ : ∀ k : E, |φ₀ k - φBar k| < γ 0 * φBar k) :
    ∃ T > (0 : ℝ), ∃ (ρ ρLin : ℝ → Vw → ℝ) (φ φLin : ℝ → E → ℝ),
      ρ 0 = ρ₀ ∧ φ 0 = φ₀ ∧ ρLin 0 = ρ₀ ∧ φLin 0 = φ₀ ∧
      G.IsInertialNonlinearODESolution ρ φ (fun _ ↦ μBar) (fun _ ↦ sBar) w (Set.Icc 0 T) ∧
      G.IsInertialLinearODESolution ρBar φBar μBar sBar ρLin φLin
        (fun _ ↦ μBar) (fun _ ↦ sBar) w (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ j : Vw, |ρ t j - ρBar j| ≤ γ t * ρBar j) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ k : E, |φ t k - φBar k| ≤ γ t * φBar k) := by
  have hρ₀_pos : ∀ j : Vw, 0 < ρ₀ j := fun j ↦ by
    have := (abs_sub_lt_iff.mp (hρ₀ j)).2; have := sub_pos.mpr hγ0_lt; nlinarith [hρBar j]
  obtain ⟨T₁, hT₁, ρ, φ, hρ_init, hφ_init, hnonlin₁⟩ :=
    G.exists_isInertialNonlinearODESolution_Icc continuous_const continuous_const hw 0 hρ₀_pos φ₀
  obtain ⟨ρLin, φLin, hρLin_init, hφLin_init, hlin_univ⟩ :=
    G.exists_isInertialLinearODESolution ρBar φBar μBar sBar
      continuous_const continuous_const hw 0 ρ₀ φ₀
  have hx_cont0 : ContinuousAt (fun τ ↦ Sum.elim (ρ τ) (φ τ)) 0 :=
    (hnonlin₁ 0 ⟨le_rfl, by linarith⟩).2.continuousAt
  have hev_ρ : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j : Vw, |ρ t j - ρBar j| < γ t * ρBar j :=
    Filter.eventually_all.mpr fun j ↦
      ((((continuous_apply (Sum.inl j)).continuousAt.comp hx_cont0).sub
        continuousAt_const).abs).eventually_lt (hγ_cont.continuousAt.mul continuousAt_const)
        (by simpa [hρ_init] using hρ₀ j)
  have hev_φ : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k : E, |φ t k - φBar k| < γ t * φBar k :=
    Filter.eventually_all.mpr fun k ↦
      ((((continuous_apply (Sum.inr k)).continuousAt.comp hx_cont0).sub
        continuousAt_const).abs).eventually_lt (hγ_cont.continuousAt.mul continuousAt_const)
        (by simpa [hφ_init] using hφ₀ k)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hev_ρ.and hev_φ)
  let T : ℝ := min T₁ (δ / 2)
  have hIcc_sub : Set.Icc 0 T ⊆ Set.Icc 0 (0 + T₁) := fun t ht ↦
    ⟨ht.1, ht.2.trans ((min_le_left _ _).trans (by linarith))⟩
  have hdist_lt : ∀ t ∈ Set.Icc 0 T, dist t 0 < δ := fun t ht ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact (ht.2.trans (min_le_right _ _)).trans_lt (half_lt_self hδ_pos)
  exact ⟨T, lt_min hT₁ (half_pos hδ_pos), ρ, ρLin, φ, φLin, hρ_init, hφ_init, hρLin_init,
    hφLin_init, fun t ht ↦ hnonlin₁ t (hIcc_sub ht), fun t _ ↦ hlin_univ t trivial,
    fun t ht j ↦ ((hδ (hdist_lt t ht)).1 j).le, fun t ht k ↦ ((hδ (hdist_lt t ht)).2 k).le⟩

/-- Arbitrary-network IVP instantiation of Theorem 2: for any finite gas network, positive nominal
state, continuous withdrawal profile `w`, `κ ∈ (0, 1)`, and initial state strictly inside the
`κ`-relative box, there exists `T > 0` together with exact nonlinear and linearized IVP solutions
on `[0, T]` satisfying the uniform variation envelope and Theorem 2's error bound. -/
theorem exists_ivp_solutions_stateError_norm_le_uniform (G : GasNetwork Vs Vw E)
    {ρBar : Vw → ℝ} (hρBar : ∀ j : Vw, 0 < ρBar j)
    {φBar : E → ℝ} (hφBar : ∀ k : E, 0 < φBar k)
    (μBar : E → ℝ) (sBar : Vs → ℝ) {w : ℝ → Vw → ℝ} (hw : Continuous w)
    {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    {ρ₀ : Vw → ℝ} {φ₀ : E → ℝ}
    (hρ₀ : ∀ j : Vw, |ρ₀ j - ρBar j| < κ * ρBar j)
    (hφ₀ : ∀ k : E, |φ₀ k - φBar k| < κ * φBar k) :
    ∃ T > (0 : ℝ), ∃ (ρ ρLin : ℝ → Vw → ℝ) (φ φLin : ℝ → E → ℝ),
      ρ 0 = ρ₀ ∧ φ 0 = φ₀ ∧ ρLin 0 = ρ₀ ∧ φLin 0 = φ₀ ∧
      G.IsInertialNonlinearODESolution ρ φ (fun _ ↦ μBar) (fun _ ↦ sBar) w (Set.Icc 0 T) ∧
      G.IsInertialLinearODESolution ρBar φBar μBar sBar ρLin φLin
        (fun _ ↦ μBar) (fun _ ↦ sBar) w (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ j : Vw, |ρ t j - ρBar j| ≤ κ * ρBar j) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ k : E, |φ t k - φBar k| ≤ κ * φBar k) ∧
      ∀ t ∈ Set.Icc 0 T,
        (open scoped Matrix.Norms.Operator in
          ‖stateError (ρ t) (ρLin t) (φ t) (φLin t)‖ ≤
            (((4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖) * κ ^ 2) / (1 - κ) ^ 2 +
              ((2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖) * κ ^ 2) / (1 - κ)) *
              ∫ τ in (0 : ℝ)..t, ‖NormedSpace.exp (τ • G.stateMatrix ρBar φBar μBar)‖) := by
  obtain ⟨T, hT, ρ, ρLin, φ, φLin, hρ, hφ, hρL, hφL, hnl, hl, hrρ, hrφ⟩ :=
    exists_ivp_solutions_within_envelope G hρBar (φBar := φBar) μBar sBar hw
      (γ := fun _ ↦ κ) continuous_const hκ₁ hρ₀ hφ₀
  refine ⟨T, hT, ρ, ρLin, φ, φLin, hρ, hφ, hρL, hφL, hnl, hl, hrρ, hrφ, fun t ht ↦ ?_⟩
  exact G.stateError_norm_le_uniform hρBar hφBar μBar sBar w hκ₀.le hκ₁ hnl hl
    ⟨hρ.trans hρL.symm, hφ.trans hφL.symm⟩ hrρ hrφ ht.1 (Set.Icc_subset_Icc_right ht.2)

/-- Arbitrary-network IVP instantiation of Theorem 3: for any finite gas network, positive nominal
state, continuous withdrawal profile `w`, continuous variation envelope `0 ≤ γ(t) ≤ γMax < 1`,
and initial state strictly inside the `γ(0)`-relative box, there exists `T > 0` together with
exact nonlinear and linearized IVP solutions on `[0, T]` satisfying the `γ`-variation envelope and
Theorem 3's error bound. -/
theorem exists_ivp_solutions_stateError_norm_le_timeVarying (G : GasNetwork Vs Vw E)
    {ρBar : Vw → ℝ} (hρBar : ∀ j : Vw, 0 < ρBar j)
    {φBar : E → ℝ} (hφBar : ∀ k : E, 0 < φBar k)
    (μBar : E → ℝ) (sBar : Vs → ℝ) {w : ℝ → Vw → ℝ} (hw : Continuous w)
    {γ : ℝ → ℝ} {γMax : ℝ} (hγ_cont : Continuous γ)
    (hγ_nonneg : ∀ t : ℝ, 0 ≤ γ t) (hγ_le : ∀ t : ℝ, γ t ≤ γMax) (hγMax : γMax < 1)
    {ρ₀ : Vw → ℝ} {φ₀ : E → ℝ}
    (hρ₀ : ∀ j : Vw, |ρ₀ j - ρBar j| < γ 0 * ρBar j)
    (hφ₀ : ∀ k : E, |φ₀ k - φBar k| < γ 0 * φBar k) :
    ∃ T > (0 : ℝ), ∃ (ρ ρLin : ℝ → Vw → ℝ) (φ φLin : ℝ → E → ℝ),
      ρ 0 = ρ₀ ∧ φ 0 = φ₀ ∧ ρLin 0 = ρ₀ ∧ φLin 0 = φ₀ ∧
      G.IsInertialNonlinearODESolution ρ φ (fun _ ↦ μBar) (fun _ ↦ sBar) w (Set.Icc 0 T) ∧
      G.IsInertialLinearODESolution ρBar φBar μBar sBar ρLin φLin
        (fun _ ↦ μBar) (fun _ ↦ sBar) w (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ j : Vw, |ρ t j - ρBar j| ≤ γ t * ρBar j) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ k : E, |φ t k - φBar k| ≤ γ t * φBar k) ∧
      ∀ t ∈ Set.Icc 0 T,
        (open scoped Matrix.Norms.Operator in
          let a := 4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖
          let b := 2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖
          let c := a / (1 - γMax) ^ 2 + b / (1 - γMax)
          ‖stateError (ρ t) (ρLin t) (φ t) (φLin t)‖ ≤
            c * ∫ τ in (0 : ℝ)..t,
              γ τ ^ 2 * ‖NormedSpace.exp ((t - τ) • G.stateMatrix ρBar φBar μBar)‖) := by
  obtain ⟨T, hT, ρ, ρLin, φ, φLin, hρ, hφ, hρL, hφL, hnl, hl, hrρ, hrφ⟩ :=
    exists_ivp_solutions_within_envelope G hρBar (φBar := φBar) μBar sBar hw
      hγ_cont (lt_of_le_of_lt (hγ_le 0) hγMax) hρ₀ hφ₀
  refine ⟨T, hT, ρ, ρLin, φ, φLin, hρ, hφ, hρL, hφL, hnl, hl, hrρ, hrφ, fun t ht ↦ ?_⟩
  exact G.stateError_norm_le_timeVarying hρBar hφBar μBar sBar w
    (fun τ _ ↦ hγ_nonneg τ) (fun τ _ ↦ hγ_le τ) hγMax hnl hl
    ⟨hρ.trans hρL.symm, hφ.trans hφL.symm⟩ hrρ hrφ ht.1 (Set.Icc_subset_Icc_right ht.2)
    ((hγ_cont.pow 2).intervalIntegrable 0 t)

/-- Concrete non-equilibrium IVP witness on `unitSubsonicPipeNetwork` with genuine time-varying
withdrawal `w(t) = π / 8 + (1 / 10) sin t`, nominal density `ρ̄ = 1`, nominal flux `φ̄ = 1 / 2`,
initial state `(ρ̄, φ̄)`, and `κ = 1 / 4`, certifying existence of both nonlinear and linearized ODE
solutions on `[0, T]` (`T > 0`) together with Theorem 2's uniform error bound. -/
theorem unitSubsonicPipe_timeVarying_ivp_witness :
    let ρBar : Fin 1 → ℝ := fun _ ↦ 1
    let φBar : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let w : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.pi / 8 + (1 / 10) * Real.sin t
    ∃ T > (0 : ℝ), ∃ (ρ ρLin : ℝ → Fin 1 → ℝ) (φ φLin : ℝ → Fin 1 → ℝ),
      ρ 0 = ρBar ∧ φ 0 = φBar ∧ ρLin 0 = ρBar ∧ φLin 0 = φBar ∧
      unitSubsonicPipeNetwork.IsInertialNonlinearODESolution ρ φ
        (fun _ _ ↦ 1) (fun _ ↦ unitSubsonicNomSupply) w (Set.Icc 0 T) ∧
      unitSubsonicPipeNetwork.IsInertialLinearODESolution
        ρBar φBar (fun _ ↦ 1) unitSubsonicNomSupply
        ρLin φLin (fun _ _ ↦ 1) (fun _ ↦ unitSubsonicNomSupply) w (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ j : Fin 1, |ρ t j - ρBar j| ≤ (1 / 4 : ℝ) * ρBar j) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ k : Fin 1, |φ t k - φBar k| ≤ (1 / 4 : ℝ) * φBar k) ∧
      ∀ t ∈ Set.Icc 0 T,
        (open scoped Matrix.Norms.Operator in
          ‖stateError (ρ t) (ρLin t) (φ t) (φLin t)‖ ≤
            (((4 * ‖unitSubsonicPipeNetwork.nominalAlpha ρBar φBar‖ * ‖ρBar‖) * (1 / 4 : ℝ) ^ 2) /
                (1 - (1 / 4 : ℝ)) ^ 2 +
              ((2 * ‖unitSubsonicPipeNetwork.nominalBeta ρBar φBar‖ * ‖φBar‖) * (1 / 4 : ℝ) ^ 2) /
                (1 - (1 / 4 : ℝ))) *
              ∫ τ in (0 : ℝ)..t,
                ‖NormedSpace.exp (τ • unitSubsonicPipeNetwork.stateMatrix
                  ρBar φBar (fun _ ↦ 1))‖) := by
  have hw : Continuous (fun (t : ℝ) (_ : Fin 1) ↦ Real.pi / 8 + (1 / 10) * Real.sin t) :=
    continuous_pi fun _ ↦ continuous_const.add (continuous_const.mul Real.continuous_sin)
  exact unitSubsonicPipeNetwork.exists_ivp_solutions_stateError_norm_le_uniform
    (ρBar := fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    (φBar := fun _ ↦ 1 / 2) (fun _ ↦ by norm_num)
    (fun _ ↦ 1) unitSubsonicNomSupply hw (by norm_num) (by norm_num)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)

/-- Concrete non-equilibrium IVP witness on `unitSubsonicPipeNetwork` instantiating Theorem 3
(`exists_ivp_solutions_stateError_norm_le_timeVarying`) with the non-constant continuous
envelope `γ(t) = 1 / 8 + (1 / 8) sin t` (`0 ≤ γ(t) ≤ 1 / 4 < 1`, `γ(0) = 1 / 8 > 0`). -/
theorem unitSubsonicPipe_timeVarying_envelope_ivp_witness :
    let ρBar : Fin 1 → ℝ := fun _ ↦ 1
    let φBar : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let w : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.pi / 8 + (1 / 10) * Real.sin t
    let γ : ℝ → ℝ := fun t ↦ 1 / 8 + (1 / 8) * Real.sin t
    let γMax : ℝ := 1 / 4
    ∃ T > (0 : ℝ), ∃ (ρ ρLin : ℝ → Fin 1 → ℝ) (φ φLin : ℝ → Fin 1 → ℝ),
      ρ 0 = ρBar ∧ φ 0 = φBar ∧ ρLin 0 = ρBar ∧ φLin 0 = φBar ∧
      unitSubsonicPipeNetwork.IsInertialNonlinearODESolution ρ φ
        (fun _ _ ↦ 1) (fun _ ↦ unitSubsonicNomSupply) w (Set.Icc 0 T) ∧
      unitSubsonicPipeNetwork.IsInertialLinearODESolution
        ρBar φBar (fun _ ↦ 1) unitSubsonicNomSupply
        ρLin φLin (fun _ _ ↦ 1) (fun _ ↦ unitSubsonicNomSupply) w (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ j : Fin 1, |ρ t j - ρBar j| ≤ γ t * ρBar j) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ k : Fin 1, |φ t k - φBar k| ≤ γ t * φBar k) ∧
      ∀ t ∈ Set.Icc 0 T,
        (open scoped Matrix.Norms.Operator in
          let a := 4 * ‖unitSubsonicPipeNetwork.nominalAlpha ρBar φBar‖ * ‖ρBar‖
          let b := 2 * ‖unitSubsonicPipeNetwork.nominalBeta ρBar φBar‖ * ‖φBar‖
          let c := a / (1 - γMax) ^ 2 + b / (1 - γMax)
          ‖stateError (ρ t) (ρLin t) (φ t) (φLin t)‖ ≤
            c * ∫ τ in (0 : ℝ)..t,
              γ τ ^ 2 * ‖NormedSpace.exp ((t - τ) • unitSubsonicPipeNetwork.stateMatrix
                ρBar φBar (fun _ ↦ 1))‖) := by
  have hw : Continuous (fun (t : ℝ) (_ : Fin 1) ↦ Real.pi / 8 + (1 / 10) * Real.sin t) :=
    continuous_pi fun _ ↦ continuous_const.add (continuous_const.mul Real.continuous_sin)
  have hγ_cont : Continuous (fun t : ℝ ↦ (1 / 8 : ℝ) + (1 / 8) * Real.sin t) :=
    continuous_const.add (continuous_const.mul Real.continuous_sin)
  have hγ_nonneg : ∀ t : ℝ, 0 ≤ (1 / 8 : ℝ) + (1 / 8) * Real.sin t := fun t ↦ by
    linarith [Real.neg_one_le_sin t]
  have hγ_le : ∀ t : ℝ, (1 / 8 : ℝ) + (1 / 8) * Real.sin t ≤ (1 / 4 : ℝ) := fun t ↦ by
    linarith [Real.sin_le_one t]
  exact unitSubsonicPipeNetwork.exists_ivp_solutions_stateError_norm_le_timeVarying
    (ρBar := fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    (φBar := fun _ ↦ 1 / 2) (fun _ ↦ by norm_num)
    (fun _ ↦ 1) unitSubsonicNomSupply hw hγ_cont hγ_nonneg hγ_le (by norm_num)
    (fun _ ↦ by norm_num [Real.sin_zero]) (fun _ ↦ by norm_num [Real.sin_zero])

end IVPErrorBounds

end GasNetwork

end Papers.arxiv_2305_06658
