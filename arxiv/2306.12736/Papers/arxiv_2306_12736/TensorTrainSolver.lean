module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra Bünger, Roland Herzog, Andreas
   Naumann, and Martin Stoll, "Uncertainty Propagation of Initial Conditions in Thermal Models",
   arXiv:2306.12736 (v1), https://arxiv.org/abs/2306.12736. Original paper copyright (c) 2023
   Alexandra Bünger, Roland Herzog, Andreas Naumann, and Martin Stoll, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2306_12736.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Space-Time Kronecker Systems, Tensor-Train Format, and Alternating Linear Scheme

This module formalizes Section 4.2 of `arXiv:2306.12736v1` (*Uncertainty Propagation of Initial
Conditions in Thermal Models* by Alexandra Bünger, Roland Herzog, Andreas Naumann, and Martin
Stoll):
1. Implicit-Euler discrete forward recurrences, homogeneous matrix-power solutions, the explicit
   lower-block-triangular inverse of `allAtOnceStiffness`, and the equivalence between step-by-step
   time stepping and the all-at-once Kronecker linear system and parameter-to-observable operator.
2. Rank-preserving Kronecker products on `twoModeTT` for `allAtOnceObs` and `allAtOnceInit`,
   direct-sum rank-doubling under `allAtOnceStiffness`, and two-mode tensor-train storage counts.
3. Multi-mode tensor-train core vectorization, core updates, and frame matrices establishing
   $\mathbf{x} = \mathbf{x}_{\neq k} x_{=k}$, alongside completion of the square, Fréchet
   differentiability, local normal-equation optimality, monotonic sweep descent for the alternating
   linear scheme (ALS), and the prior-preconditioned misfit Hessian factorization.

## Main declarations

* `Papers.«arxiv-2306.12736».discreteForwardState`,
  `Papers.«arxiv-2306.12736».discreteForwardState_iff_euler`,
  `Papers.«arxiv-2306.12736».discreteForwardState_zero_input`: implicit-Euler forward trajectory,
  difference-equation characterization, and homogeneous closed-form formula.
* `Papers.«arxiv-2306.12736».stackTimeVec`, `Papers.«arxiv-2306.12736».zeroAtInit`,
  `Papers.«arxiv-2306.12736».initBlockEmbed`, `Papers.«arxiv-2306.12736».allAtOnceStiffnessInv`,
  `Papers.«arxiv-2306.12736».allAtOnceLinearParamToObs`: space-time stacking/embedding operators,
  explicit block-lower-triangular inverse, all-at-once system and parameter-to-observable
  equivalences, and block structure of the discrete sensitivity matrix.
* `Papers.«arxiv-2306.12736».twoModeIdx`, `Papers.«arxiv-2306.12736».kronecker_mulVec_twoModeTT`,
  `Papers.«arxiv-2306.12736».allAtOnceObs_mulVec_twoModeTT`,
  `Papers.«arxiv-2306.12736».allAtOnceInit_mulVec_twoModeTT`,
  `Papers.«arxiv-2306.12736».allAtOnceStiffness_mulVec_twoModeTT`,
  `Papers.«arxiv-2306.12736».sumRank_twoModeTT_interior`,
  `Papers.«arxiv-2306.12736».storageCount_twoModeTT`: Kronecker rank preservation, rank-sum action
  of `allAtOnceStiffness`, interior bond rank of the two-mode sum, and two-mode tensor-train
  parameter count.
* `Papers.«arxiv-2306.12736».ttVecCore`, `Papers.«arxiv-2306.12736».ttUpdateCore`,
  `Papers.«arxiv-2306.12736».ttFrameMatrix`, `Papers.«arxiv-2306.12736».eval_ttUpdateCore`,
  `Papers.«arxiv-2306.12736».eval_eq_ttFrameMatrix_mulVec`: `d`-mode tensor-train core linearity.
* `Papers.«arxiv-2306.12736».alsLocalDerivCLM`,
  `Papers.«arxiv-2306.12736».hasFDerivAt_alsEnergy_mulVec`,
  `Papers.«arxiv-2306.12736».fderiv_alsEnergy_mulVec_eq_zero_iff`,
  `Papers.«arxiv-2306.12736».alsEnergy_ttUpdateCore_le`,
  `Papers.«arxiv-2306.12736».preconditionedMisfitHessian_allAtOnce_eq`: ALS global and local
  optimality, Fréchet derivative and normal equations, and prior-preconditioned all-at-once misfit
  Hessian.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.12736v1`), Section
`\label{sub:low_rank_time_discretization}`:
* `\label{eq:fully_discrete_forward_problem}`, `\label{eq:parameter_to_observables}`,
  `\label{eq:kronecker}`: `discreteForwardState`, `discreteForwardState_iff_euler`,
  `discreteForwardState_zero_input`, `stackTimeVec`, `zeroAtInit`, `initBlockEmbed`,
  `allAtOnceStiffnessInv`, `allAtOnceStiffness_mul_inv`, `inv_mul_allAtOnceStiffness`,
  `allAtOnceStiffness_inv_eq`, `allAtOnceStiffness_mulVec_eq_iff`,
  `allAtOnceStiffness_one_mulVec_eq_iff`, `allAtOnceStiffness_two_mulVec_ne`,
  `stackTimeVec_obs_discreteForwardState`, `allAtOnceLinearParamToObs`,
  `allAtOnceLinearParamToObs_block_eq`, `allAtOnceObs_mul_inv_mul_init_eq`.
* `\label{eq:TT_representation}`, `\label{table:setupPO}`: `twoModeIdx`,
  `kronecker_mulVec_twoModeTT`, `allAtOnceObs_mulVec_twoModeTT`, `allAtOnceInit_mulVec_twoModeTT`,
  `allAtOnceStiffness_mulVec_twoModeTT`, `sumRank_twoModeTT_interior`, `storageCount_twoModeTT`,
  `storageCount_twoModeTT_benchmark_lt`.
* `\label{eq:energy}`, `\label{eq:local:energy}`, `\label{eq:local:system}`: `ttVecCore`,
  `ttUpdateCore`, `ttFrameMatrix`, `eval_ttUpdateCore`, `eval_eq_ttFrameMatrix_mulVec`,
  `mInner_inv_mulVec_sub_eq_alsEnergy`, `alsEnergy_inv_mulVec_le`, `alsEnergy_eq_inv_mulVec_iff`,
  `alsEnergy_mulVec_dotProduct_first`, `alsEnergy_mulVec_dotProduct_reduced`, `alsLocalDerivCLM`,
  `hasFDerivAt_alsEnergy_mulVec`, `fderiv_alsEnergy_mulVec_eq_zero_iff`,
  `alsEnergy_mulVec_le_of_alsReducedMatrix_mulVec_eq`, `alsEnergy_ttUpdateCore_le`,
  `alsReducedMatrix_mulVec_eq_iff_of_posDef`, `alsEnergy_mulVec_unique_min_of_posDef`,
  `preconditionedMisfitHessian_allAtOnce_eq`.
-/

public section

open Matrix
open scoped Kronecker

namespace Papers.arxiv_2306_12736

private lemma mulVec_eq_iff_eq_inv_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : IsUnit A.det) (v b : m → ℝ) : A *ᵥ v = b ↔ v = A⁻¹ *ᵥ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]⟩
  rw [← h, mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec]

/-! ### 1. Implicit-Euler Recurrence & All-at-Once Kronecker System -/

section DiscreteForward

/-- Positive definiteness of $\tau \mathcal{K} + \mathcal{M}$ for `ℳ.PosDef`, `𝒦.PosSemidef`,
`0 ≤ τ`. -/
theorem posDef_eulerStepMatrix {nx : Type*} {ℳ 𝒦 : Matrix nx nx ℝ} (hℳ : ℳ.PosDef)
    (h𝒦 : 𝒦.PosSemidef) {τ : ℝ} (hτ : 0 ≤ τ) : (τ • 𝒦 + ℳ).PosDef :=
  hℳ.posSemidef_add (h𝒦.smul hτ)

/-- Space-time vector stacking $\mathbf{v}_{(s, i)} = v_s(i)$ across discrete time steps. -/
def stackTimeVec {α : Type*} {nt : ℕ} (v : Fin (nt + 1) → α → ℝ) : Fin (nt + 1) × α → ℝ :=
  fun p ↦ v p.1 p.2

/-- Definitional unfolding of `stackTimeVec`. -/
theorem stackTimeVec_def {α : Type*} {nt : ℕ} (v : Fin (nt + 1) → α → ℝ) :
    stackTimeVec v = fun p ↦ v p.1 p.2 := by rfl

@[simp, grind =] theorem stackTimeVec_apply {α : Type*} {nt : ℕ} (v : Fin (nt + 1) → α → ℝ)
    (p : Fin (nt + 1) × α) : stackTimeVec v p = v p.1 p.2 := by rfl

/-- Space-time input vector $[0; u_1; \dots; u_{n_t}]$ zeroed at the initial time step `s = 0`. -/
def zeroAtInit {nt : ℕ} {nu : Type*} (u : Fin (nt + 1) → nu → ℝ) : Fin (nt + 1) × nu → ℝ :=
  fun p ↦ if p.1 = 0 then 0 else u p.1 p.2

/-- Definitional unfolding of `zeroAtInit`. -/
theorem zeroAtInit_def {nt : ℕ} {nu : Type*} (u : Fin (nt + 1) → nu → ℝ) :
    zeroAtInit u = fun p ↦ if p.1 = 0 then 0 else u p.1 p.2 := by rfl

@[simp, grind =] theorem zeroAtInit_apply {nt : ℕ} {nu : Type*} (u : Fin (nt + 1) → nu → ℝ)
    (p : Fin (nt + 1) × nu) : zeroAtInit u p = if p.1 = 0 then 0 else u p.1 p.2 := by rfl

/-- Initial-time block embedding $E_0$ mapping $x_0$ to $[x_0; 0; \dots; 0]$. -/
def initBlockEmbed (nt : ℕ) (nx : Type*) [DecidableEq nx] : Matrix (Fin (nt + 1) × nx) nx ℝ :=
  Matrix.of fun p j ↦ if p.1 = 0 ∧ p.2 = j then 1 else 0

/-- Definitional unfolding of `initBlockEmbed`. -/
theorem initBlockEmbed_def (nt : ℕ) (nx : Type*) [DecidableEq nx] :
    initBlockEmbed nt nx = Matrix.of fun p j ↦ if p.1 = 0 ∧ p.2 = j then 1 else 0 := by rfl

@[simp, grind =] theorem initBlockEmbed_apply (nt : ℕ) (nx : Type*) [DecidableEq nx]
    (p : Fin (nt + 1) × nx) (j : nx) :
    initBlockEmbed nt nx p j = if p.1 = 0 ∧ p.2 = j then 1 else 0 := by rfl

private lemma allAtOnceStiffness_mulVec_zero {nx : Type*} [Fintype nx] (nt : ℕ) (τ : ℝ)
    (ℳ 𝒦 : Matrix nx nx ℝ) (w : Fin (nt + 1) × nx → ℝ) (i : nx) :
    (allAtOnceStiffness nt τ ℳ 𝒦 *ᵥ w) (0, i) = ((τ • 𝒦 + ℳ) *ᵥ fun k ↦ w (0, k)) i := by
  simp only [mulVec, dotProduct, allAtOnceStiffness_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : Fin (nt + 1))]
  · simp [bidiagTimeMat_apply]
  · exact fun r _ hr ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [bidiagTimeMat_apply, hr.symm]
  · exact fun h ↦ absurd (Finset.mem_univ 0) h

private lemma allAtOnceStiffness_mulVec_succ {nx : Type*} [Fintype nx] (nt : ℕ) (τ : ℝ)
    (ℳ 𝒦 : Matrix nx nx ℝ) (w : Fin (nt + 1) × nx → ℝ) (s : Fin nt) (i : nx) :
    (allAtOnceStiffness nt τ ℳ 𝒦 *ᵥ w) (s.succ, i) =
      ((τ • 𝒦 + ℳ) *ᵥ (fun k ↦ w (s.succ, k)) - ℳ *ᵥ (fun k ↦ w (s.castSucc, k))) i := by
  simp only [mulVec, dotProduct, allAtOnceStiffness_apply, Fintype.sum_prod_type]
  have hne : s.succ ≠ s.castSucc := fun h ↦ by
    have hv := congr_arg Fin.val h; simp [Fin.val_castSucc] at hv
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s.succ),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ s.castSucc⟩)]
  have hrest : ∑ r ∈ (Finset.univ.erase s.succ).erase s.castSucc,
      ∑ k : nx, (τ * ((1 : Matrix _ _ ℝ) s.succ r * 𝒦 i k) +
        bidiagTimeMat (nt + 1) s.succ r * ℳ i k) * w (r, k) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    have hr1 : r ≠ s.castSucc := (Finset.mem_erase.mp hr).1
    have hr2 : r ≠ s.succ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    simp [bidiagTimeMat_apply, hr2.symm, show s.1 ≠ r.1 from fun hv ↦
      hr1 (Fin.ext (by simp [Fin.val_castSucc, hv]))]
  have h1 : ∑ k : nx, (τ * ((1 : Matrix _ _ ℝ) s.succ s.succ * 𝒦 i k) +
      bidiagTimeMat (nt + 1) s.succ s.succ * ℳ i k) * w (s.succ, k) =
      ∑ k : nx, (τ * 𝒦 i k + ℳ i k) * w (s.succ, k) := by simp [bidiagTimeMat_apply]
  have h2 : ∑ k : nx, (τ * ((1 : Matrix _ _ ℝ) s.succ s.castSucc * 𝒦 i k) +
      bidiagTimeMat (nt + 1) s.succ s.castSucc * ℳ i k) * w (s.castSucc, k) =
      -(∑ k : nx, ℳ i k * w (s.castSucc, k)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [bidiagTimeMat_apply, hne, Fin.val_castSucc]
  rw [hrest, add_zero, h1, h2]; simp [mulVec, dotProduct, sub_eq_add_neg]

private lemma allAtOnceObs_mulVec_stackTimeVec {nx ny : Type*} [Fintype nx] (nt : ℕ)
    (C : Matrix ny nx ℝ) (x : Fin (nt + 1) → nx → ℝ) :
    allAtOnceObs nt C *ᵥ stackTimeVec x = stackTimeVec fun s ↦ C *ᵥ x s := by
  ext ⟨s, i⟩
  simp only [mulVec, dotProduct, allAtOnceObs_apply, stackTimeVec_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · simp
  · exact fun r _ hr ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hr.symm]
  · exact fun hs ↦ absurd (Finset.mem_univ s) hs

private lemma allAtOnceInput_mulVec_zeroAtInit {nx nu : Type*} [Fintype nu] (nt : ℕ)
    (N : Matrix nx nu ℝ) (u : Fin (nt + 1) → nu → ℝ) (p : Fin (nt + 1) × nx) :
    (allAtOnceInput nt N *ᵥ zeroAtInit u) p = if p.1 = 0 then 0 else (N *ᵥ u p.1) p.2 := by
  rcases p with ⟨s, i⟩
  simp only [mulVec, dotProduct, allAtOnceInput_apply, zeroAtInit_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · by_cases hs : s = 0 <;> simp [hs]
  · exact fun r _ hr ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hr.symm]
  · exact fun hs ↦ absurd (Finset.mem_univ s) hs

section FiniteSpatial

variable {nx ny nu : Type*} [Fintype nx] [DecidableEq nx]

/-- Implicit-Euler discrete forward trajectory solving $x_0 = x_0$ and
$(\tau \mathcal{K} + \mathcal{M}) x_{s + 1} = \mathcal{M} x_s + \tau N u_{s + 1}$. -/
noncomputable def discreteForwardState [Fintype nu] {nt : ℕ} (ℳ 𝒦 : Matrix nx nx ℝ)
    (N : Matrix nx nu ℝ) (τ : ℝ) (u : Fin (nt + 1) → nu → ℝ) (x0 : nx → ℝ) :
    Fin (nt + 1) → nx → ℝ :=
  Fin.induction x0 fun s prev ↦ (τ • 𝒦 + ℳ)⁻¹ *ᵥ (ℳ *ᵥ prev + τ • (N *ᵥ u s.succ))

/-- Definitional unfolding of `discreteForwardState`. -/
theorem discreteForwardState_def [Fintype nu] {nt : ℕ} (ℳ 𝒦 : Matrix nx nx ℝ)
    (N : Matrix nx nu ℝ) (τ : ℝ) (u : Fin (nt + 1) → nu → ℝ) (x0 : nx → ℝ) :
    discreteForwardState ℳ 𝒦 N τ u x0 =
      Fin.induction x0 fun s prev ↦ (τ • 𝒦 + ℳ)⁻¹ *ᵥ (ℳ *ᵥ prev + τ • (N *ᵥ u s.succ)) := by rfl

@[simp, grind =] theorem discreteForwardState_zero [Fintype nu] {nt : ℕ} (ℳ 𝒦 : Matrix nx nx ℝ)
    (N : Matrix nx nu ℝ) (τ : ℝ) (u : Fin (nt + 1) → nu → ℝ) (x0 : nx → ℝ) :
    discreteForwardState ℳ 𝒦 N τ u x0 0 = x0 := by rfl

@[simp, grind =] theorem discreteForwardState_succ [Fintype nu] {nt : ℕ} (ℳ 𝒦 : Matrix nx nx ℝ)
    (N : Matrix nx nu ℝ) (τ : ℝ) (u : Fin (nt + 1) → nu → ℝ) (x0 : nx → ℝ) (s : Fin nt) :
    discreteForwardState ℳ 𝒦 N τ u x0 s.succ =
      (τ • 𝒦 + ℳ)⁻¹ *ᵥ (ℳ *ᵥ discreteForwardState ℳ 𝒦 N τ u x0 s.castSucc +
        τ • (N *ᵥ u s.succ)) := by rfl

private lemma step_eq_iff_inv_mulVec {ℳ 𝒦 : Matrix nx nx ℝ} {τ : ℝ}
    (hS : IsUnit (τ • 𝒦 + ℳ).det) (v w rhs : nx → ℝ) :
    (τ • 𝒦 + ℳ) *ᵥ v - ℳ *ᵥ w = rhs ↔ v = (τ • 𝒦 + ℳ)⁻¹ *ᵥ (ℳ *ᵥ w + rhs) := by
  rw [sub_eq_iff_eq_add', mulVec_eq_iff_eq_inv_mulVec hS]

private lemma discreteForwardState_iff_cleared [Fintype nu] {nt : ℕ} {ℳ 𝒦 : Matrix nx nx ℝ}
    {τ : ℝ} (hS : IsUnit (τ • 𝒦 + ℳ).det) (N : Matrix nx nu ℝ) (u : Fin (nt + 1) → nu → ℝ)
    (x0 : nx → ℝ) (x : Fin (nt + 1) → nx → ℝ) :
    (x 0 = x0 ∧
      ∀ s : Fin nt, (τ • 𝒦 + ℳ) *ᵥ x s.succ - ℳ *ᵥ x s.castSucc = τ • (N *ᵥ u s.succ)) ↔
      x = discreteForwardState ℳ 𝒦 N τ u x0 := by
  refine ⟨fun ⟨h0, hstep⟩ ↦ funext fun s ↦ ?_, ?_⟩
  · induction s using Fin.induction with
    | zero => simpa using h0
    | succ s ih =>
      rw [discreteForwardState_succ, ← ih]
      exact (step_eq_iff_inv_mulVec hS (x s.succ) (x s.castSucc) _).mp (hstep s)
  · rintro rfl; exact ⟨rfl, fun s ↦ (step_eq_iff_inv_mulVec hS _ _ _).mpr rfl⟩

/-- Equivalence between $(\mathcal{M} x_{s + 1} - \mathcal{M} x_s) / \tau = -\mathcal{K} x_{s + 1}
+ N u_{s + 1}$ with $x_0 = x_0$ and `discreteForwardState`. -/
theorem discreteForwardState_iff_euler [Fintype nu] {nt : ℕ} {ℳ 𝒦 : Matrix nx nx ℝ} {τ : ℝ}
    (hS : IsUnit (τ • 𝒦 + ℳ).det) (hτ : τ ≠ 0) (N : Matrix nx nu ℝ)
    (u : Fin (nt + 1) → nu → ℝ) (x0 : nx → ℝ) (x : Fin (nt + 1) → nx → ℝ) :
    (x 0 = x0 ∧ ∀ s : Fin nt,
      (1 / τ) • (ℳ *ᵥ x s.succ - ℳ *ᵥ x s.castSucc) = -(𝒦 *ᵥ x s.succ) + N *ᵥ u s.succ) ↔
      x = discreteForwardState ℳ 𝒦 N τ u x0 := by
  rw [← discreteForwardState_iff_cleared hS N u x0 x]
  refine and_congr_right' (forall_congr' fun s ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
  · have hmul := congr_arg (τ • ·) h
    rw [smul_smul, mul_one_div_cancel hτ, one_smul] at hmul
    ext i; have hi := congr_fun hmul i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, add_mulVec, smul_mulVec,
      smul_eq_mul] at hi ⊢; linarith
  · have hsub : ℳ *ᵥ x s.succ - ℳ *ᵥ x s.castSucc = τ • (-(𝒦 *ᵥ x s.succ) + N *ᵥ u s.succ) := by
      ext i; have hi := congr_fun h i
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, add_mulVec, smul_mulVec,
        smul_eq_mul] at hi ⊢; linarith
    rw [hsub, smul_smul, one_div_mul_cancel hτ, one_smul]

/-- Closed-form homogeneous representation $x_s = ((\tau \mathcal{K} + \mathcal{M})^{-1}
\mathcal{M})^s x_0$ of `discreteForwardState`. -/
theorem discreteForwardState_zero_input [Fintype nu] {nt : ℕ} (ℳ 𝒦 : Matrix nx nx ℝ)
    (N : Matrix nx nu ℝ) (τ : ℝ) (x0 : nx → ℝ) (s : Fin (nt + 1)) :
    discreteForwardState ℳ 𝒦 N τ 0 x0 s = (((τ • 𝒦 + ℳ)⁻¹ * ℳ) ^ s.1) *ᵥ x0 := by
  induction s using Fin.induction with
  | zero => simp
  | succ s ih =>
    rw [discreteForwardState_succ, Pi.zero_apply, mulVec_zero, smul_zero, add_zero, ih,
      mulVec_mulVec, mulVec_mulVec, ← pow_succ', Fin.val_castSucc, Fin.val_succ]

/-- Determinant invertibility of $\tau \mathcal{K} + \mathcal{M}$ for `ℳ.PosDef`, `𝒦.PosSemidef`,
`0 ≤ τ`. -/
theorem isUnit_det_eulerStepMatrix {ℳ 𝒦 : Matrix nx nx ℝ} (hℳ : ℳ.PosDef) (h𝒦 : 𝒦.PosSemidef)
    {τ : ℝ} (hτ : 0 ≤ τ) : IsUnit (τ • 𝒦 + ℳ).det :=
  isUnit_iff_ne_zero.mpr (posDef_eulerStepMatrix hℳ h𝒦 hτ).det_pos.ne'

@[simp, grind =] theorem initBlockEmbed_mulVec_apply (nt : ℕ) (x0 : nx → ℝ)
    (p : Fin (nt + 1) × nx) :
    (initBlockEmbed nt nx *ᵥ x0) p = if p.1 = 0 then x0 p.2 else 0 := by
  simp only [mulVec, dotProduct, initBlockEmbed_apply]; by_cases hp : p.1 = 0 <;> simp [hp]

private lemma initBlockEmbed_mul_transpose (nt : ℕ) :
    initBlockEmbed nt nx * (initBlockEmbed nt nx)ᵀ = e00Mat (nt + 1) ⊗ₖ (1 : Matrix nx nx ℝ) := by
  ext ⟨s, i⟩ ⟨r, j⟩
  simp only [Matrix.mul_apply, transpose_apply, initBlockEmbed_apply, kroneckerMap_apply,
    e00Mat_apply, Matrix.one_apply, Fin.ext_iff, Fin.val_zero]
  by_cases hs : s.1 = 0 <;> by_cases hr : r.1 = 0 <;> by_cases hij : i = j
  · subst hij; simp [hs, hr]
  · simp [hs, hr, hij]
  all_goals simp [hs, hr]

/-- Explicit lower-block-triangular inverse of `allAtOnceStiffness nt τ ℳ 𝒦`, with `(s, r)` block
`(((τ • 𝒦 + ℳ)⁻¹ * ℳ) ^ (s.1 - r.1)) * (τ • 𝒦 + ℳ)⁻¹` for `r.1 ≤ s.1` and `0` otherwise. -/
noncomputable def allAtOnceStiffnessInv (nt : ℕ) (τ : ℝ) (ℳ 𝒦 : Matrix nx nx ℝ) :
    Matrix (Fin (nt + 1) × nx) (Fin (nt + 1) × nx) ℝ :=
  Matrix.of fun p q ↦
    if q.1.1 ≤ p.1.1 then ((((τ • 𝒦 + ℳ)⁻¹ * ℳ) ^ (p.1.1 - q.1.1)) * (τ • 𝒦 + ℳ)⁻¹) p.2 q.2
    else 0

/-- Definitional unfolding of `allAtOnceStiffnessInv`. -/
theorem allAtOnceStiffnessInv_def (nt : ℕ) (τ : ℝ) (ℳ 𝒦 : Matrix nx nx ℝ) :
    allAtOnceStiffnessInv nt τ ℳ 𝒦 =
      Matrix.of fun p q ↦
        if q.1.1 ≤ p.1.1 then ((((τ • 𝒦 + ℳ)⁻¹ * ℳ) ^ (p.1.1 - q.1.1)) * (τ • 𝒦 + ℳ)⁻¹) p.2 q.2
        else 0 := by rfl

@[simp, grind =] theorem allAtOnceStiffnessInv_apply (nt : ℕ) (τ : ℝ) (ℳ 𝒦 : Matrix nx nx ℝ)
    (p q : Fin (nt + 1) × nx) :
    allAtOnceStiffnessInv nt τ ℳ 𝒦 p q =
      if q.1.1 ≤ p.1.1 then ((((τ • 𝒦 + ℳ)⁻¹ * ℳ) ^ (p.1.1 - q.1.1)) * (τ • 𝒦 + ℳ)⁻¹) p.2 q.2
      else 0 := by rfl

private lemma inv_col_of_le {nt : ℕ} (τ : ℝ) (ℳ 𝒦 : Matrix nx nx ℝ) {r t : Fin (nt + 1)}
    (h : t.1 ≤ r.1) (j : nx) :
    (fun k ↦ allAtOnceStiffnessInv nt τ ℳ 𝒦 (r, k) (t, j)) =
      fun k ↦ ((((τ • 𝒦 + ℳ)⁻¹ * ℳ) ^ (r.1 - t.1)) * (τ • 𝒦 + ℳ)⁻¹) k j :=
  funext fun _ ↦ by simp [allAtOnceStiffnessInv_apply, h]

private lemma inv_col_of_not_le {nt : ℕ} (τ : ℝ) (ℳ 𝒦 : Matrix nx nx ℝ) {r t : Fin (nt + 1)}
    (h : ¬ t.1 ≤ r.1) (j : nx) :
    (fun k ↦ allAtOnceStiffnessInv nt τ ℳ 𝒦 (r, k) (t, j)) = 0 :=
  funext fun _ ↦ by simp [allAtOnceStiffnessInv_apply, h]

/-- Right inverse identity $\mathbf{K} \mathbf{K}_{\mathrm{inv}} = I$ for `allAtOnceStiffness`. -/
theorem allAtOnceStiffness_mul_inv (nt : ℕ) {τ : ℝ} {ℳ 𝒦 : Matrix nx nx ℝ}
    (hS : IsUnit (τ • 𝒦 + ℳ).det) :
    allAtOnceStiffness nt τ ℳ 𝒦 * allAtOnceStiffnessInv nt τ ℳ 𝒦 = 1 := by
  ext ⟨s, i⟩ ⟨t, j⟩
  change (allAtOnceStiffness nt τ ℳ 𝒦 *ᵥ
    fun r ↦ allAtOnceStiffnessInv nt τ ℳ 𝒦 r (t, j)) (s, i) = (1 : Matrix _ _ ℝ) (s, i) (t, j)
  cases s using Fin.cases with
  | zero =>
    rw [allAtOnceStiffness_mulVec_zero]
    by_cases ht : t = 0
    · subst ht; rw [inv_col_of_le τ ℳ 𝒦 le_rfl]; simp only [Nat.sub_self, pow_zero, Matrix.one_mul]
      change ((τ • 𝒦 + ℳ) * (τ • 𝒦 + ℳ)⁻¹) i j = (1 : Matrix _ _ ℝ) (0, i) (0, j)
      rw [mul_nonsing_inv _ hS]; simp [Matrix.one_apply]
    · have htval : ¬ t.1 ≤ (0 : Fin (nt + 1)).1 := fun hle ↦
        ht (Fin.ext (Nat.eq_zero_of_le_zero hle))
      rw [inv_col_of_not_le τ ℳ 𝒦 htval, mulVec_zero, Pi.zero_apply]; simp [Ne.symm ht]
  | succ s =>
    rw [allAtOnceStiffness_mulVec_succ]
    by_cases hts : t.1 ≤ s.1
    · have hts' : t.1 ≤ s.succ.1 := by simp [Nat.le_succ_of_le hts]
      have hsub : s.succ.1 - t.1 = (s.1 - t.1) + 1 := by simp; omega
      have hts_c : t.1 ≤ s.castSucc.1 := by simpa [Fin.val_castSucc] using hts
      rw [inv_col_of_le τ ℳ 𝒦 hts', inv_col_of_le τ ℳ 𝒦 hts_c, hsub, Fin.val_castSucc,
        Pi.sub_apply]
      change ((τ • 𝒦 + ℳ) * ((((τ • 𝒦 + ℳ)⁻¹ * ℳ) ^ ((s.1 - t.1) + 1)) * (τ • 𝒦 + ℳ)⁻¹)) i j -
        (ℳ * ((((τ • 𝒦 + ℳ)⁻¹ * ℳ) ^ (s.1 - t.1)) * (τ • 𝒦 + ℳ)⁻¹)) i j =
        (1 : Matrix _ _ ℝ) (s.succ, i) (t, j)
      have hmat : (τ • 𝒦 + ℳ) * ((((τ • 𝒦 + ℳ)⁻¹ * ℳ) ^ ((s.1 - t.1) + 1)) * (τ • 𝒦 + ℳ)⁻¹) =
          ℳ * ((((τ • 𝒦 + ℳ)⁻¹ * ℳ) ^ (s.1 - t.1)) * (τ • 𝒦 + ℳ)⁻¹) := by
        rw [pow_succ', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          mul_nonsing_inv _ hS, Matrix.one_mul, Matrix.mul_assoc]
      have hne : s.succ ≠ t := fun h ↦ by have hv := congr_arg Fin.val h; simp at hv; omega
      rw [hmat, sub_self]; simp [hne]
    · by_cases hteq : t = s.succ
      · subst hteq
        have hnot : ¬ s.succ.1 ≤ s.castSucc.1 := by simp [Fin.val_castSucc]
        rw [inv_col_of_le τ ℳ 𝒦 le_rfl, inv_col_of_not_le τ ℳ 𝒦 hnot, mulVec_zero, sub_zero]
        simp only [Nat.sub_self, pow_zero, Matrix.one_mul]
        change ((τ • 𝒦 + ℳ) * (τ • 𝒦 + ℳ)⁻¹) i j = (1 : Matrix _ _ ℝ) (s.succ, i) (s.succ, j)
        rw [mul_nonsing_inv _ hS]; simp [Matrix.one_apply]
      · have hgt : ¬ t.1 ≤ s.succ.1 := fun hle ↦ by
          rcases Nat.eq_or_lt_of_le hle with heq | hlt
          · exact hteq (Fin.ext heq)
          · exact hts (Nat.lt_succ_iff.mp hlt)
        have hgt_c : ¬ t.1 ≤ s.castSucc.1 := by simpa [Fin.val_castSucc] using hts
        rw [inv_col_of_not_le τ ℳ 𝒦 hgt, inv_col_of_not_le τ ℳ 𝒦 hgt_c, mulVec_zero, mulVec_zero,
          sub_self, Pi.zero_apply]; simp [Ne.symm hteq]

/-- Left inverse identity $\mathbf{K}_{\mathrm{inv}} \mathbf{K} = I$ for `allAtOnceStiffness`. -/
theorem inv_mul_allAtOnceStiffness (nt : ℕ) {τ : ℝ} {ℳ 𝒦 : Matrix nx nx ℝ}
    (hS : IsUnit (τ • 𝒦 + ℳ).det) :
    allAtOnceStiffnessInv nt τ ℳ 𝒦 * allAtOnceStiffness nt τ ℳ 𝒦 = 1 :=
  mul_eq_one_comm.mp (allAtOnceStiffness_mul_inv nt hS)

/-- Invertibility of `allAtOnceStiffness nt τ ℳ 𝒦` when `IsUnit (τ • 𝒦 + ℳ).det`. -/
theorem isUnit_allAtOnceStiffness (nt : ℕ) {τ : ℝ} {ℳ 𝒦 : Matrix nx nx ℝ}
    (hS : IsUnit (τ • 𝒦 + ℳ).det) : IsUnit (allAtOnceStiffness nt τ ℳ 𝒦) :=
  IsUnit.of_mul_eq_one _ (allAtOnceStiffness_mul_inv nt hS)

/-- Determinant invertibility of `allAtOnceStiffness nt τ ℳ 𝒦` when `IsUnit (τ • 𝒦 + ℳ).det`. -/
theorem isUnit_det_allAtOnceStiffness (nt : ℕ) {τ : ℝ} {ℳ 𝒦 : Matrix nx nx ℝ}
    (hS : IsUnit (τ • 𝒦 + ℳ).det) : IsUnit (allAtOnceStiffness nt τ ℳ 𝒦).det :=
  (isUnit_iff_isUnit_det _).mp (isUnit_allAtOnceStiffness nt hS)

/-- Exact inverse formula `(allAtOnceStiffness nt τ ℳ 𝒦)⁻¹ = allAtOnceStiffnessInv nt τ ℳ 𝒦`. -/
theorem allAtOnceStiffness_inv_eq (nt : ℕ) {τ : ℝ} {ℳ 𝒦 : Matrix nx nx ℝ}
    (hS : IsUnit (τ • 𝒦 + ℳ).det) :
    (allAtOnceStiffness nt τ ℳ 𝒦)⁻¹ = allAtOnceStiffnessInv nt τ ℳ 𝒦 :=
  inv_eq_right_inv (allAtOnceStiffness_mul_inv nt hS)

/-- Invertibility and inverse formula for `allAtOnceStiffness` when `ℳ.PosDef`, `𝒦.PosSemidef`,
`0 ≤ τ`. -/
theorem allAtOnceStiffness_inv_eq_of_posDef (nt : ℕ) {τ : ℝ} {ℳ 𝒦 : Matrix nx nx ℝ}
    (hℳ : ℳ.PosDef) (h𝒦 : 𝒦.PosSemidef) (hτ : 0 ≤ τ) :
    IsUnit (allAtOnceStiffness nt τ ℳ 𝒦).det ∧
      (allAtOnceStiffness nt τ ℳ 𝒦)⁻¹ = allAtOnceStiffnessInv nt τ ℳ 𝒦 :=
  ⟨isUnit_det_allAtOnceStiffness nt (isUnit_det_eulerStepMatrix hℳ h𝒦 hτ),
    allAtOnceStiffness_inv_eq nt (isUnit_det_eulerStepMatrix hℳ h𝒦 hτ)⟩

private lemma allAtOnceInit_mulVec_initBlockEmbed (nt : ℕ) (τ : ℝ) (ℳ 𝒦 : Matrix nx nx ℝ)
    (x0 : nx → ℝ) (p : Fin (nt + 1) × nx) :
    (allAtOnceInit nt τ ℳ 𝒦 *ᵥ (initBlockEmbed nt nx *ᵥ x0)) p =
      if p.1 = 0 then ((τ • 𝒦 + ℳ) *ᵥ x0) p.2 else 0 := by
  rcases p with ⟨s, i⟩
  simp only [mulVec, dotProduct, allAtOnceInit_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : Fin (nt + 1))]
  · by_cases hs : s = 0
    · subst hs; simp [e00Mat_apply]
    · simp [e00Mat_apply, hs, show s.1 ≠ 0 from fun hv ↦ hs (Fin.ext hv)]
  · exact fun r _ hr ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hr]
  · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0

/-- Exact equivalence between $\mathbf{K} \mathbf{x} = \tau \mathbf{N} \mathbf{u} +
\mathbf{M}_0 E_0 x_0$ and `stackTimeVec (discreteForwardState ℳ 𝒦 N τ u x0)`. -/
theorem allAtOnceStiffness_mulVec_eq_iff [Fintype nu] {nt : ℕ} {ℳ 𝒦 : Matrix nx nx ℝ} {τ : ℝ}
    (hS : IsUnit (τ • 𝒦 + ℳ).det) (N : Matrix nx nu ℝ) (u : Fin (nt + 1) → nu → ℝ)
    (x0 : nx → ℝ) (x : Fin (nt + 1) × nx → ℝ) :
    allAtOnceStiffness nt τ ℳ 𝒦 *ᵥ x =
        τ • (allAtOnceInput nt N *ᵥ zeroAtInit u) +
          allAtOnceInit nt τ ℳ 𝒦 *ᵥ (initBlockEmbed nt nx *ᵥ x0) ↔
      x = stackTimeVec (discreteForwardState ℳ 𝒦 N τ u x0) := by
  let xs : Fin (nt + 1) → nx → ℝ := fun s i ↦ x (s, i)
  have hx : (x = stackTimeVec (discreteForwardState ℳ 𝒦 N τ u x0)) ↔
      xs = discreteForwardState ℳ 𝒦 N τ u x0 :=
    ⟨fun h ↦ funext fun s ↦ funext fun i ↦ congr_fun h (s, i),
      fun h ↦ funext fun ⟨s, i⟩ ↦ congr_fun (congr_fun h s) i⟩
  rw [hx, ← discreteForwardState_iff_cleared hS N u x0 xs]
  refine ⟨fun h ↦ ⟨?_, fun s ↦ funext fun i ↦ ?_⟩, fun ⟨h0, hstep⟩ ↦ funext fun ⟨s, i⟩ ↦ ?_⟩
  · have h0 : (τ • 𝒦 + ℳ) *ᵥ xs 0 = (τ • 𝒦 + ℳ) *ᵥ x0 := funext fun i ↦ by
      have hi := congr_fun h (0, i)
      rw [allAtOnceStiffness_mulVec_zero, Pi.add_apply, Pi.smul_apply,
        allAtOnceInput_mulVec_zeroAtInit, allAtOnceInit_mulVec_initBlockEmbed] at hi
      simpa using hi
    rw [(mulVec_eq_iff_eq_inv_mulVec hS _ _).mp h0, mulVec_mulVec, nonsing_inv_mul _ hS, one_mulVec]
  · have hi := congr_fun h (s.succ, i)
    rw [allAtOnceStiffness_mulVec_succ, Pi.add_apply, Pi.smul_apply,
      allAtOnceInput_mulVec_zeroAtInit, allAtOnceInit_mulVec_initBlockEmbed] at hi
    simpa [Fin.succ_ne_zero] using hi
  · cases s using Fin.cases with
    | zero =>
      rw [allAtOnceStiffness_mulVec_zero, Pi.add_apply, Pi.smul_apply,
        allAtOnceInput_mulVec_zeroAtInit, allAtOnceInit_mulVec_initBlockEmbed]
      have hxs0 : (fun k ↦ x (0, k)) = x0 := h0; simp [hxs0]
    | succ s =>
      rw [allAtOnceStiffness_mulVec_succ, Pi.add_apply, Pi.smul_apply,
        allAtOnceInput_mulVec_zeroAtInit, allAtOnceInit_mulVec_initBlockEmbed]
      simpa [Fin.succ_ne_zero] using congr_fun (hstep s) i

/-- Unit-step (`τ = 1`) specialization of `allAtOnceStiffness_mulVec_eq_iff`. -/
theorem allAtOnceStiffness_one_mulVec_eq_iff [Fintype nu] {nt : ℕ} {ℳ 𝒦 : Matrix nx nx ℝ}
    (hS : IsUnit ((1 : ℝ) • 𝒦 + ℳ).det) (N : Matrix nx nu ℝ) (u : Fin (nt + 1) → nu → ℝ)
    (x0 : nx → ℝ) (x : Fin (nt + 1) × nx → ℝ) :
    allAtOnceStiffness nt 1 ℳ 𝒦 *ᵥ x =
        allAtOnceInput nt N *ᵥ zeroAtInit u +
          allAtOnceInit nt 1 ℳ 𝒦 *ᵥ (initBlockEmbed nt nx *ᵥ x0) ↔
      x = stackTimeVec (discreteForwardState ℳ 𝒦 N 1 u x0) := by
  simpa [one_smul] using allAtOnceStiffness_mulVec_eq_iff hS N u x0 x

/-- Non-unit time-step witness (`τ = 2`): when $N u_1 \neq 0$, the stacked trajectory differs from
the unscaled right-hand side $\mathbf{N} \mathbf{u} + \mathbf{M}_0 \mathbf{x}_0$. -/
theorem allAtOnceStiffness_two_mulVec_ne [Fintype nu] {nt : ℕ} {ℳ 𝒦 : Matrix nx nx ℝ}
    (hS : IsUnit ((2 : ℝ) • 𝒦 + ℳ).det) (N : Matrix nx nu ℝ) (u : Fin (nt + 2) → nu → ℝ)
    (x0 : nx → ℝ) (hu : N *ᵥ u 1 ≠ 0) :
    allAtOnceStiffness (nt + 1) 2 ℳ 𝒦 *ᵥ stackTimeVec (discreteForwardState ℳ 𝒦 N 2 u x0) ≠
      allAtOnceInput (nt + 1) N *ᵥ zeroAtInit u +
        allAtOnceInit (nt + 1) 2 ℳ 𝒦 *ᵥ (initBlockEmbed (nt + 1) nx *ᵥ x0) := by
  have htrue := (allAtOnceStiffness_mulVec_eq_iff hS N u x0
    (stackTimeVec (discreteForwardState ℳ 𝒦 N 2 u x0))).mpr rfl
  intro hfalse; rw [htrue] at hfalse; refine hu (funext fun i ↦ ?_)
  rw [Pi.zero_apply]; have hi := congr_fun hfalse (1, i)
  have h10 : (1 : Fin (nt + 2)) ≠ 0 := by simp
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    allAtOnceInput_mulVec_zeroAtInit] at hi
  simp only [h10, ↓reduceIte] at hi; linarith

/-- All-at-once parameter-to-observable representation
$\mathbf{y} = \mathbf{C} \mathbf{K}^{-1} (\tau \mathbf{N} \mathbf{u} + \mathbf{M}_0 E_0 x_0)$. -/
theorem stackTimeVec_obs_discreteForwardState [Fintype nu] {nt : ℕ} {ℳ 𝒦 : Matrix nx nx ℝ} {τ : ℝ}
    (hS : IsUnit (τ • 𝒦 + ℳ).det) (N : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (u : Fin (nt + 1) → nu → ℝ) (x0 : nx → ℝ) :
    stackTimeVec (fun s ↦ C *ᵥ discreteForwardState ℳ 𝒦 N τ u x0 s) =
      (allAtOnceObs nt C * (allAtOnceStiffness nt τ ℳ 𝒦)⁻¹) *ᵥ
        (τ • (allAtOnceInput nt N *ᵥ zeroAtInit u) +
          allAtOnceInit nt τ ℳ 𝒦 *ᵥ (initBlockEmbed nt nx *ᵥ x0)) := by
  rw [← allAtOnceObs_mulVec_stackTimeVec, ← mulVec_mulVec]; congr 1
  have hsys := (allAtOnceStiffness_mulVec_eq_iff hS N u x0
    (stackTimeVec (discreteForwardState ℳ 𝒦 N τ u x0))).mpr rfl
  rw [← hsys, mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_allAtOnceStiffness nt hS), one_mulVec]

/-- Linear part $F = \mathbf{C} \mathbf{K}^{-1} \mathbf{M}_0 E_0$ of the all-at-once discrete
parameter-to-observable map. -/
noncomputable def allAtOnceLinearParamToObs (nt : ℕ) (τ : ℝ) (ℳ 𝒦 : Matrix nx nx ℝ)
    (C : Matrix ny nx ℝ) : Matrix (Fin (nt + 1) × ny) nx ℝ :=
  allAtOnceObs nt C * (allAtOnceStiffness nt τ ℳ 𝒦)⁻¹ *
    allAtOnceInit nt τ ℳ 𝒦 * initBlockEmbed nt nx

/-- Definitional unfolding of `allAtOnceLinearParamToObs`. -/
theorem allAtOnceLinearParamToObs_def (nt : ℕ) (τ : ℝ) (ℳ 𝒦 : Matrix nx nx ℝ)
    (C : Matrix ny nx ℝ) :
    allAtOnceLinearParamToObs nt τ ℳ 𝒦 C =
      allAtOnceObs nt C * (allAtOnceStiffness nt τ ℳ 𝒦)⁻¹ *
        allAtOnceInit nt τ ℳ 𝒦 * initBlockEmbed nt nx := by rfl

/-- Block-row formula: block row `s` of `allAtOnceLinearParamToObs` equals
$C ((\tau \mathcal{K} + \mathcal{M})^{-1} \mathcal{M})^s$. -/
theorem allAtOnceLinearParamToObs_block_eq {nt : ℕ} {τ : ℝ} {ℳ 𝒦 : Matrix nx nx ℝ}
    (hS : IsUnit (τ • 𝒦 + ℳ).det) (C : Matrix ny nx ℝ) (s : Fin (nt + 1)) (i : ny) (j : nx) :
    allAtOnceLinearParamToObs nt τ ℳ 𝒦 C (s, i) j =
      (C * (((τ • 𝒦 + ℳ)⁻¹ * ℳ) ^ s.1)) i j := by
  have hobs := stackTimeVec_obs_discreteForwardState (nt := nt) hS (0 : Matrix nx Unit ℝ) C
    (0 : Fin (nt + 1) → Unit → ℝ) (Pi.single j (1 : ℝ))
  have hzero : zeroAtInit (0 : Fin (nt + 1) → Unit → ℝ) = 0 := funext fun p ↦ by simp
  rw [hzero, mulVec_zero, smul_zero, zero_add] at hobs
  have hmul : allAtOnceLinearParamToObs nt τ ℳ 𝒦 C *ᵥ Pi.single j (1 : ℝ) =
      stackTimeVec (fun r ↦ C *ᵥ discreteForwardState ℳ 𝒦 (0 : Matrix nx Unit ℝ) τ 0
        (Pi.single j 1) r) := by
    rw [allAtOnceLinearParamToObs_def, hobs, ← mulVec_mulVec, ← mulVec_mulVec]
  have heval := congr_fun hmul (s, i)
  rwa [mulVec_single_one, col_apply, stackTimeVec_apply, discreteForwardState_zero_input,
    mulVec_mulVec, mulVec_single_one, col_apply] at heval

/-- Relationship $\mathbf{C} \mathbf{K}^{-1} \mathbf{M}_0 = F E_0^{\mathsf{T}}$ between the
space-time operator on padded vectors and `allAtOnceLinearParamToObs`. -/
theorem allAtOnceObs_mul_inv_mul_init_eq (nt : ℕ) (τ : ℝ) (ℳ 𝒦 : Matrix nx nx ℝ)
    (C : Matrix ny nx ℝ) :
    allAtOnceObs nt C * (allAtOnceStiffness nt τ ℳ 𝒦)⁻¹ * allAtOnceInit nt τ ℳ 𝒦 =
      allAtOnceLinearParamToObs nt τ ℳ 𝒦 C * (initBlockEmbed nt nx)ᵀ := by
  rw [allAtOnceLinearParamToObs_def, Matrix.mul_assoc _ (initBlockEmbed nt nx),
    initBlockEmbed_mul_transpose, Matrix.mul_assoc (allAtOnceObs nt C * _)]
  congr 1; rw [allAtOnceInit_def, ← mul_kronecker_mul, Matrix.mul_one]; congr 1
  ext a b; simp only [Matrix.mul_apply, e00Mat_apply]
  rw [Finset.sum_eq_single (0 : Fin (nt + 1))]
  · by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0 <;> simp [ha, hb]
  · exact fun k _ hk ↦ by simp [show k.1 ≠ 0 from fun hv ↦ hk (Fin.ext hv)]
  · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0

end FiniteSpatial

end DiscreteForward

/-! ### 2. Two-Mode Tensor-Train Kronecker Algebra & Storage Complexity -/

section TwoModeTTAlgebra

/-- Pair multi-index `(i, j)` for a two-mode tensor-train decomposition of shape `![m, n]`. -/
def twoModeIdx {m n : ℕ} (i : Fin m) (j : Fin n) : (q : Fin 2) → Fin (![m, n] q) :=
  fun | ⟨0, _⟩ => i | ⟨1, _⟩ => j

/-- Definitional unfolding of `twoModeIdx`. -/
theorem twoModeIdx_def {m n : ℕ} (i : Fin m) (j : Fin n) :
    twoModeIdx i j = fun | ⟨0, _⟩ => i | ⟨1, _⟩ => j := by rfl

@[simp, grind =] theorem twoModeIdx_zero {m n : ℕ} (i : Fin m) (j : Fin n) :
    twoModeIdx i j 0 = i := by rfl

@[simp, grind =] theorem twoModeIdx_one {m n : ℕ} (i : Fin m) (j : Fin n) :
    twoModeIdx i j 1 = j := by rfl

/-- Kronecker matrix-vector product on `twoModeTT r x1 x2` preserves rank `r`, applying `A` to each
first-mode factor `x1 α` and `B` to each second-mode factor `x2 α`. -/
theorem kronecker_mulVec_twoModeTT {m m' n n' : ℕ} (r : ℕ) (A : Matrix (Fin m') (Fin m) ℝ)
    (B : Matrix (Fin n') (Fin n) ℝ) (x1 : Fin r → Fin m → ℝ) (x2 : Fin r → Fin n → ℝ)
    (i' : Fin m') (j' : Fin n') :
    ((A ⊗ₖ B) *ᵥ fun p ↦ (twoModeTT r x1 x2).eval (twoModeIdx p.1 p.2)) (i', j') =
      (twoModeTT r (fun α ↦ A *ᵥ x1 α) (fun α ↦ B *ᵥ x2 α)).eval (twoModeIdx i' j') := by
  rw [twoModeTT_eval]
  change (∑ p : Fin m × Fin n,
      (A ⊗ₖ B) (i', j') p * (twoModeTT r x1 x2).eval (twoModeIdx p.1 p.2)) =
    ∑ α : Fin r, (∑ i : Fin m, A i' i * x1 α i) * ∑ j : Fin n, B j' j * x2 α j
  rw [Fintype.sum_prod_type]
  have heval : ∀ (i : Fin m) (j : Fin n),
      (twoModeTT r x1 x2).eval (twoModeIdx i j) = ∑ α : Fin r, x1 α i * x2 α j :=
    fun i j ↦ twoModeTT_eval r x1 x2 (twoModeIdx i j)
  have h1 : ∑ x : Fin m, ∑ y : Fin n,
      (A ⊗ₖ B) (i', j') (x, y) * (twoModeTT r x1 x2).eval (twoModeIdx x y) =
      ∑ x : Fin m, ∑ α : Fin r, ∑ y : Fin n, A i' x * B j' y * (x1 α x * x2 α y) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [kroneckerMap_apply, heval, Finset.mul_sum]
  rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Applying `allAtOnceObs nt C` to `twoModeTT r x1 x2` acts only on the spatial cores `x2 α` and
preserves rank `r`. -/
theorem allAtOnceObs_mulVec_twoModeTT {nt nx ny : ℕ} (r : ℕ) (C : Matrix (Fin ny) (Fin nx) ℝ)
    (x1 : Fin r → Fin (nt + 1) → ℝ) (x2 : Fin r → Fin nx → ℝ) (s : Fin (nt + 1)) (i : Fin ny) :
    (allAtOnceObs nt C *ᵥ fun p ↦ (twoModeTT r x1 x2).eval (twoModeIdx p.1 p.2)) (s, i) =
      (twoModeTT r x1 (fun α ↦ C *ᵥ x2 α)).eval (twoModeIdx s i) := by
  rw [allAtOnceObs_def, kronecker_mulVec_twoModeTT]; simp [one_mulVec]

/-- Applying `allAtOnceInit nt τ ℳ 𝒦` to `twoModeTT r x1 x2` preserves rank `r` via per-mode
matrix-vector products. -/
theorem allAtOnceInit_mulVec_twoModeTT {nt nx : ℕ} (r : ℕ) (τ : ℝ)
    (ℳ 𝒦 : Matrix (Fin nx) (Fin nx) ℝ) (x1 : Fin r → Fin (nt + 1) → ℝ) (x2 : Fin r → Fin nx → ℝ)
    (s : Fin (nt + 1)) (i : Fin nx) :
    (allAtOnceInit nt τ ℳ 𝒦 *ᵥ fun p ↦ (twoModeTT r x1 x2).eval (twoModeIdx p.1 p.2)) (s, i) =
      (twoModeTT r (fun α ↦ e00Mat (nt + 1) *ᵥ x1 α)
        (fun α ↦ (τ • 𝒦 + ℳ) *ᵥ x2 α)).eval (twoModeIdx s i) := by
  rw [allAtOnceInit_def, kronecker_mulVec_twoModeTT]

/-- Applying `allAtOnceStiffness nt τ ℳ 𝒦` to `twoModeTT r x1 x2` yields the direct sum of two
rank-`r` two-mode tensor trains of interior bond rank `r + r`. -/
theorem allAtOnceStiffness_mulVec_twoModeTT {nt nx : ℕ} (r : ℕ) (τ : ℝ)
    (ℳ 𝒦 : Matrix (Fin nx) (Fin nx) ℝ) (x1 : Fin r → Fin (nt + 1) → ℝ) (x2 : Fin r → Fin nx → ℝ)
    (s : Fin (nt + 1)) (i : Fin nx) :
    (allAtOnceStiffness nt τ ℳ 𝒦 *ᵥ
        fun p ↦ (twoModeTT r x1 x2).eval (twoModeIdx p.1 p.2)) (s, i) =
      ((twoModeTT r x1 (fun α ↦ (τ • 𝒦) *ᵥ x2 α)).add
        (twoModeTT r (fun α ↦ bidiagTimeMat (nt + 1) *ᵥ x1 α) (fun α ↦ ℳ *ᵥ x2 α))
        rfl rfl rfl rfl).eval (twoModeIdx s i) := by
  have hsmul : τ • ((1 : Matrix (Fin (nt + 1)) (Fin (nt + 1)) ℝ) ⊗ₖ 𝒦) =
      (1 : Matrix (Fin (nt + 1)) (Fin (nt + 1)) ℝ) ⊗ₖ (τ • 𝒦) := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [mul_left_comm]
  rw [allAtOnceStiffness_def, hsmul, add_mulVec, Pi.add_apply, kronecker_mulVec_twoModeTT,
    kronecker_mulVec_twoModeTT, TensorTrain.TTDecomposition.eval_add _ _ rfl rfl rfl rfl (by omega),
    Pi.add_apply]; simp [one_mulVec]

/-- Interior bond rank of the direct sum of two rank-`r` two-mode tensor trains equals `r + r`. -/
theorem sumRank_twoModeTT_interior (r : ℕ) :
    TensorTrain.sumRank ![1, r, 1] ![1, r, 1] 1 = r + r :=
  TensorTrain.sumRank_interior ![1, r, 1] ![1, r, 1] (by decide) (by decide)

/-- Exact scalar parameter count `r * (m + n)` of a two-mode tensor train `![m, n]`,
`![1, r, 1]`. -/
theorem storageCount_twoModeTT (m n r : ℕ) :
    TensorTrain.storageCount 2 ![m, n] ![1, r, 1] = r * (m + n) := by
  rw [TensorTrain.storageCount_def, Fin.sum_univ_two]
  change 1 * m * r + r * n * 1 = r * (m + n); ring

/-- Benchmark memory comparison (`nt = 120`, `ny = 17`, `nx = 75000`, `r = 50`): `3,756,050`
two-mode tensor-train parameters versus `154,275,000` dense sensitivity entries. -/
theorem storageCount_twoModeTT_benchmark_lt :
    TensorTrain.storageCount 2 ![121, 75000] ![1, 50, 1] = 3756050 ∧
      121 * 17 * 75000 = 154275000 ∧
      TensorTrain.storageCount 2 ![121, 75000] ![1, 50, 1] < 121 * 17 * 75000 := by
  rw [storageCount_twoModeTT]; norm_num

end TwoModeTTAlgebra

/-! ### 3. Tensor-Train Core Linearity, ALS Optimality, & Preconditioned Misfit Hessian -/

section CoreLinearity

section CoreOps

variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}

/-- Vectorization $x_{=p}$ of the `p`-th core of a `d`-mode tensor-train decomposition `T`. -/
def ttVecCore (T : TensorTrain.TTDecomposition d n r ℝ) (p : Fin d) :
    Fin (r p.castSucc) × Fin (n p) × Fin (r p.succ) → ℝ :=
  fun idx ↦ T.cores p idx.1 idx.2.1 idx.2.2

/-- Definitional unfolding of `ttVecCore`. -/
theorem ttVecCore_def (T : TensorTrain.TTDecomposition d n r ℝ) (p : Fin d) :
    ttVecCore T p = fun idx ↦ T.cores p idx.1 idx.2.1 idx.2.2 := by rfl

@[simp, grind =] theorem ttVecCore_apply (T : TensorTrain.TTDecomposition d n r ℝ) (p : Fin d)
    (idx : Fin (r p.castSucc) × Fin (n p) × Fin (r p.succ)) :
    ttVecCore T p idx = T.cores p idx.1 idx.2.1 idx.2.2 := by rfl

/-- Tensor-train decomposition obtained from `T` by replacing core `p` with `c`. -/
def ttUpdateCore (T : TensorTrain.TTDecomposition d n r ℝ) (p : Fin d)
    (c : Fin (r p.castSucc) × Fin (n p) × Fin (r p.succ) → ℝ) :
    TensorTrain.TTDecomposition d n r ℝ where
  cores q α s β := if h : q = p then c (h ▸ α, h ▸ s, h ▸ β) else T.cores q α s β

/-- Definitional unfolding of `ttUpdateCore`. -/
theorem ttUpdateCore_def (T : TensorTrain.TTDecomposition d n r ℝ) (p : Fin d)
    (c : Fin (r p.castSucc) × Fin (n p) × Fin (r p.succ) → ℝ) :
    ttUpdateCore T p c =
      { cores := fun q α s β ↦
          if h : q = p then c (h ▸ α, h ▸ s, h ▸ β) else T.cores q α s β } := by rfl

@[simp, grind =] theorem ttUpdateCore_cores_same (T : TensorTrain.TTDecomposition d n r ℝ)
    (p : Fin d) (c : Fin (r p.castSucc) × Fin (n p) × Fin (r p.succ) → ℝ)
    (α : Fin (r p.castSucc)) (s : Fin (n p)) (β : Fin (r p.succ)) :
    (ttUpdateCore T p c).cores p α s β = c (α, s, β) := by simp [ttUpdateCore_def]

@[simp, grind =] theorem ttUpdateCore_cores_ne (T : TensorTrain.TTDecomposition d n r ℝ)
    {p q : Fin d} (hq : q ≠ p) (c : Fin (r p.castSucc) × Fin (n p) × Fin (r p.succ) → ℝ)
    (α : Fin (r q.castSucc)) (s : Fin (n q)) (β : Fin (r q.succ)) :
    (ttUpdateCore T p c).cores q α s β = T.cores q α s β := by simp [ttUpdateCore_def, hq]

@[simp, grind =] theorem ttUpdateCore_ttVecCore (T : TensorTrain.TTDecomposition d n r ℝ)
    (p : Fin d) : ttUpdateCore T p (ttVecCore T p) = T := by
  ext q α s β; by_cases h : q = p; · subst h; simp
  · simp [h]

private lemma prefixMat_ttUpdateCore_of_le (T : TensorTrain.TTDecomposition d n r ℝ) (p : Fin d)
    (c : Fin (r p.castSucc) × Fin (n p) × Fin (r p.succ) → ℝ)
    (k : ℕ) (hk : k ≤ d) (hkp : k ≤ p.1) (i : (q : Fin d) → Fin (n q)) :
    (ttUpdateCore T p c).prefixMat k hk i = T.prefixMat k hk i := by
  induction k with
  | zero =>
    rw [TensorTrain.TTDecomposition.prefixMat_zero, TensorTrain.TTDecomposition.prefixMat_zero]
  | succ k ih =>
    have hne : (⟨k, hk⟩ : Fin d) ≠ p := fun h ↦ by
      have hv := congr_arg Fin.val h; simp at hv; omega
    have hsl : (ttUpdateCore T p c).slice ⟨k, hk⟩ (i ⟨k, hk⟩) = T.slice ⟨k, hk⟩ (i ⟨k, hk⟩) := by
      ext α β; simp [hne]
    rw [TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_succ,
      ih (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hkp), hsl]

private lemma suffixMat_ttUpdateCore_of_gt (T : TensorTrain.TTDecomposition d n r ℝ) (p : Fin d)
    (c : Fin (r p.castSucc) × Fin (n p) × Fin (r p.succ) → ℝ)
    (k : ℕ) (hk : k ≤ d) (hpk : p.1 < k) (i : (q : Fin d) → Fin (n q)) :
    (ttUpdateCore T p c).suffixMat k hk i = T.suffixMat k hk i := by
  generalize hm : d - k = m
  induction m generalizing k with
  | zero =>
    have hkd : k = d := by omega
    subst hkd; simp
  | succ m ih =>
    have hlt : k < d := by omega
    have hne : (⟨k, hlt⟩ : Fin d) ≠ p := fun h ↦ by
      have hv := congr_arg Fin.val h; simp at hv; omega
    have hsl : (ttUpdateCore T p c).slice ⟨k, hlt⟩ (i ⟨k, hlt⟩) =
        T.slice ⟨k, hlt⟩ (i ⟨k, hlt⟩) := by ext α β; simp [hne]
    rw [TensorTrain.TTDecomposition.suffixMat_eq_slice_mul _ k hlt,
      TensorTrain.TTDecomposition.suffixMat_eq_slice_mul _ k hlt, hsl,
      ih (k + 1) hlt (Nat.lt_succ_of_lt hpk) (by omega)]

section FrameMatrix

variable [NeZero (r 0)] [NeZero (r (Fin.last d))]

/-- Frame matrix $\mathbf{x}_{\neq p}$ of a `d`-mode tensor-train decomposition `T` at mode `p`. -/
def ttFrameMatrix (T : TensorTrain.TTDecomposition d n r ℝ) (p : Fin d) :
    Matrix ((q : Fin d) → Fin (n q))
      (Fin (r p.castSucc) × Fin (n p) × Fin (r p.succ)) ℝ :=
  Matrix.of fun i idx ↦
    if i p = idx.2.1 then
      T.prefixMat p.1 p.2.le i ⟨0, NeZero.pos (r 0)⟩ idx.1 *
        T.suffixMat (p.1 + 1) p.2 i idx.2.2 ⟨0, NeZero.pos (r (Fin.last d))⟩
    else 0

/-- Definitional unfolding of `ttFrameMatrix`. -/
theorem ttFrameMatrix_def (T : TensorTrain.TTDecomposition d n r ℝ) (p : Fin d) :
    ttFrameMatrix T p =
      Matrix.of fun i idx ↦
        if i p = idx.2.1 then
          T.prefixMat p.1 p.2.le i ⟨0, NeZero.pos (r 0)⟩ idx.1 *
            T.suffixMat (p.1 + 1) p.2 i idx.2.2 ⟨0, NeZero.pos (r (Fin.last d))⟩
        else 0 := by rfl

@[simp, grind =] theorem ttFrameMatrix_apply (T : TensorTrain.TTDecomposition d n r ℝ) (p : Fin d)
    (i : (q : Fin d) → Fin (n q)) (idx : Fin (r p.castSucc) × Fin (n p) × Fin (r p.succ)) :
    ttFrameMatrix T p i idx =
      if i p = idx.2.1 then
        T.prefixMat p.1 p.2.le i ⟨0, NeZero.pos (r 0)⟩ idx.1 *
          T.suffixMat (p.1 + 1) p.2 i idx.2.2 ⟨0, NeZero.pos (r (Fin.last d))⟩
      else 0 := by rfl

@[simp, grind =] theorem ttFrameMatrix_ttUpdateCore (T : TensorTrain.TTDecomposition d n r ℝ)
    (p : Fin d) (c : Fin (r p.castSucc) × Fin (n p) × Fin (r p.succ) → ℝ) :
    ttFrameMatrix (ttUpdateCore T p c) p = ttFrameMatrix T p := by
  ext i idx; simp only [ttFrameMatrix_apply]
  rw [prefixMat_ttUpdateCore_of_le T p c p.1 p.2.le le_rfl i,
    suffixMat_ttUpdateCore_of_gt T p c (p.1 + 1) p.2 (Nat.lt_succ_self p.1) i]

/-- Single-core linearity: `(ttUpdateCore T p c).eval = ttFrameMatrix T p *ᵥ c`. -/
theorem eval_ttUpdateCore (T : TensorTrain.TTDecomposition d n r ℝ) (p : Fin d)
    (c : Fin (r p.castSucc) × Fin (n p) × Fin (r p.succ) → ℝ) :
    (ttUpdateCore T p c).eval = ttFrameMatrix T p *ᵥ c := by
  ext i
  rw [(ttUpdateCore T p c).eval_eq_sum_prefix_slice_suffix p i,
    prefixMat_ttUpdateCore_of_le T p c p.1 p.2.le le_rfl i,
    suffixMat_ttUpdateCore_of_gt T p c (p.1 + 1) p.2 (Nat.lt_succ_self p.1) i]
  simp only [mulVec, dotProduct, ttFrameMatrix_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single (i p)]
  · simp only [↓reduceIte, ttUpdateCore_cores_same]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact fun s _ hs ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hs.symm]
  · exact fun hi ↦ absurd (Finset.mem_univ (i p)) hi

/-- Core-frame factorization $\mathbf{x} = \mathbf{x}_{\neq p} x_{=p}$ of `T` at mode `p`. -/
theorem eval_eq_ttFrameMatrix_mulVec (T : TensorTrain.TTDecomposition d n r ℝ) (p : Fin d) :
    T.eval = ttFrameMatrix T p *ᵥ ttVecCore T p := by
  rw [← eval_ttUpdateCore, ttUpdateCore_ttVecCore]

/-- Column `idx` of `ttFrameMatrix T p` evaluates `T` with core `p` replaced by `Pi.single idx 1`.
-/
theorem ttFrameMatrix_apply_eq_eval_single (T : TensorTrain.TTDecomposition d n r ℝ) (p : Fin d)
    (i : (q : Fin d) → Fin (n q)) (idx : Fin (r p.castSucc) × Fin (n p) × Fin (r p.succ)) :
    ttFrameMatrix T p i idx = (ttUpdateCore T p (Pi.single idx 1)).eval i := by
  rw [eval_ttUpdateCore, mulVec_single_one, col_apply]

end FrameMatrix

end CoreOps

/-- Explicit mode-`0` frame matrix of `twoModeTT r x1 x2`. -/
theorem ttFrameMatrix_twoModeTT_zero {m n : ℕ} (r : ℕ)
    (x1 : Fin r → Fin m → ℝ) (x2 : Fin r → Fin n → ℝ) (i0 : Fin m) (i1 : Fin n)
    (idx : Fin (![1, r, 1] (0 : Fin 2).castSucc) × Fin (![m, n] 0) ×
      Fin (![1, r, 1] (0 : Fin 2).succ)) :
    ttFrameMatrix (twoModeTT r x1 x2) 0 (twoModeIdx i0 i1) idx =
      if i0.1 = idx.2.1.1 then x2 idx.2.2 i1 else 0 := by
  rw [ttFrameMatrix_apply]; dsimp only [Fin.val_zero, zero_add]
  rw [TensorTrain.TTDecomposition.prefixMat_zero,
    TensorTrain.TTDecomposition.suffixMat_eq_slice_mul _ 1 (by decide),
    TensorTrain.TTDecomposition.suffixMat_last, Matrix.mul_one]
  have ha : idx.1 = ⟨0, NeZero.pos (![1, r, 1] 0)⟩ := Fin.ext (Nat.lt_one_iff.mp idx.1.2)
  have hiff : (twoModeIdx i0 i1 0 = idx.2.1) ↔ i0.1 = idx.2.1.1 := Fin.ext_iff
  by_cases h : i0.1 = idx.2.1.1
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, ha]
    simp only [Matrix.one_apply_eq, one_mul, TensorTrain.TTDecomposition.slice_apply]
    exact twoModeTT_cores_one r x1 x2 idx.2.2 i1 _
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Explicit mode-`1` frame matrix of `twoModeTT r x1 x2`. -/
theorem ttFrameMatrix_twoModeTT_one {m n : ℕ} (r : ℕ)
    (x1 : Fin r → Fin m → ℝ) (x2 : Fin r → Fin n → ℝ) (i0 : Fin m) (i1 : Fin n)
    (idx : Fin (![1, r, 1] (1 : Fin 2).castSucc) × Fin (![m, n] 1) ×
      Fin (![1, r, 1] (1 : Fin 2).succ)) :
    ttFrameMatrix (twoModeTT r x1 x2) 1 (twoModeIdx i0 i1) idx =
      if i1.1 = idx.2.1.1 then x1 idx.1 i0 else 0 := by
  rw [ttFrameMatrix_apply]; dsimp only [Fin.val_one]
  rw [TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_zero,
    Matrix.one_mul, TensorTrain.TTDecomposition.suffixMat_last]
  have hb : idx.2.2 = ⟨0, NeZero.pos (![1, r, 1] (Fin.last 2))⟩ :=
    Fin.ext (Nat.lt_one_iff.mp idx.2.2.2)
  have hiff : (twoModeIdx i0 i1 1 = idx.2.1) ↔ i1.1 = idx.2.1.1 := Fin.ext_iff
  by_cases h : i1.1 = idx.2.1.1
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, hb]
    simp only [Matrix.one_apply_eq, mul_one, TensorTrain.TTDecomposition.slice_apply]
    exact twoModeTT_cores_zero r x1 x2 _ i0 idx.1
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

end CoreLinearity

section ALSOptimality

section GlobalALS

variable {N : Type*} [Fintype N]

private lemma mInner_sub_eq_alsEnergy_add {K : Matrix N N ℝ} (hK : K.IsSymm)
    {b xStar : N → ℝ} (hxStar : K *ᵥ xStar = b) (x : N → ℝ) :
    mInner K (xStar - x) (xStar - x) = alsEnergy K b x + mInner K xStar xStar := by
  have hsymm : xStar ⬝ᵥ (K *ᵥ x) = x ⬝ᵥ b := by rw [← hxStar, hK.dotProduct_mulVec_comm]
  rw [mInner_def, mInner_def, alsEnergy_def, mulVec_sub, sub_dotProduct, dotProduct_sub,
    dotProduct_sub, hsymm, hxStar]; ring

private lemma alsEnergy_sub_eq_mInner {K : Matrix N N ℝ} (hK : K.IsSymm)
    {b xStar : N → ℝ} (hxStar : K *ᵥ xStar = b) (x : N → ℝ) :
    alsEnergy K b x - alsEnergy K b xStar = mInner K (xStar - x) (xStar - x) := by
  have h1 := mInner_sub_eq_alsEnergy_add hK hxStar x
  have h0 := mInner_sub_eq_alsEnergy_add hK hxStar xStar
  rw [sub_self, mInner_zero_left] at h0; linarith

/-- Completion of the square $\|x_* - x\|_K^2 = J(x) + \|x_*\|_K^2$ for $x_* = K^{-1} b$. -/
theorem mInner_inv_mulVec_sub_eq_alsEnergy [DecidableEq N] {K : Matrix N N ℝ}
    (hK : K.IsSymm) (hdet : IsUnit K.det) (b x : N → ℝ) :
    mInner K (K⁻¹ *ᵥ b - x) (K⁻¹ *ᵥ b - x) =
      alsEnergy K b x + mInner K (K⁻¹ *ᵥ b) (K⁻¹ *ᵥ b) :=
  mInner_sub_eq_alsEnergy_add hK ((mulVec_eq_iff_eq_inv_mulVec hdet _ _).mpr rfl) x

/-- Global minimization of `alsEnergy K b` at $x_* = K^{-1} b$ when `K` is positive definite. -/
theorem alsEnergy_inv_mulVec_le [DecidableEq N] {K : Matrix N N ℝ} (hK : K.PosDef)
    (b x : N → ℝ) : alsEnergy K b (K⁻¹ *ᵥ b) ≤ alsEnergy K b x := by
  have hdet : IsUnit K.det := isUnit_iff_ne_zero.mpr hK.det_pos.ne'
  have hdiff := alsEnergy_sub_eq_mInner hK.isHermitian.isSymm
    ((mulVec_eq_iff_eq_inv_mulVec hdet (K⁻¹ *ᵥ b) b).mpr rfl) x
  have hnn := mInner_self_nonneg hK.posSemidef (K⁻¹ *ᵥ b - x); linarith

/-- Strict uniqueness of the global minimizer $x_* = K^{-1} b$ of `alsEnergy K b` for `K.PosDef`.
-/
theorem alsEnergy_eq_inv_mulVec_iff [DecidableEq N] {K : Matrix N N ℝ} (hK : K.PosDef)
    (b x : N → ℝ) : alsEnergy K b x = alsEnergy K b (K⁻¹ *ᵥ b) ↔ x = K⁻¹ *ᵥ b := by
  have hdet : IsUnit K.det := isUnit_iff_ne_zero.mpr hK.det_pos.ne'
  have hdiff := alsEnergy_sub_eq_mInner hK.isHermitian.isSymm
    ((mulVec_eq_iff_eq_inv_mulVec hdet (K⁻¹ *ᵥ b) b).mpr rfl) x
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hm0 : mInner K (K⁻¹ *ᵥ b - x) (K⁻¹ *ᵥ b - x) = 0 := by linarith
  by_contra hne
  exact (mInner_self_pos hK (sub_ne_zero.mpr (Ne.symm hne))).ne' hm0

end GlobalALS

section LocalALS

variable {N loc : Type*} [Fintype N] [Fintype loc]

/-- First inner-product form of the local ALS energy $J(X_{\neq k} c)$. -/
theorem alsEnergy_mulVec_dotProduct_first (K : Matrix N N ℝ) (Xne : Matrix N loc ℝ) (b : N → ℝ)
    (c : loc → ℝ) :
    alsEnergy K b (Xne *ᵥ c) = (K *ᵥ (Xne *ᵥ c)) ⬝ᵥ (Xne *ᵥ c) - 2 * (b ⬝ᵥ (Xne *ᵥ c)) := by
  rw [alsEnergy_def, dotProduct_comm (Xne *ᵥ c), dotProduct_comm (Xne *ᵥ c) b]

/-- Reduced inner-product form of the local ALS energy $J(X_{\neq k} c)$. -/
theorem alsEnergy_mulVec_dotProduct_reduced (K : Matrix N N ℝ) (Xne : Matrix N loc ℝ) (b : N → ℝ)
    (c : loc → ℝ) :
    alsEnergy K b (Xne *ᵥ c) =
      (alsReducedMatrix K Xne *ᵥ c) ⬝ᵥ c - 2 * (alsReducedRHS Xne b ⬝ᵥ c) := by
  rw [alsEnergy_mulVec, alsEnergy_def, dotProduct_comm c, dotProduct_comm c]

/-- Continuous linear Fréchet-derivative functional of the local ALS energy at `c`. -/
def alsLocalDerivCLM (K : Matrix N N ℝ) (Xne : Matrix N loc ℝ) (b : N → ℝ) (c : loc → ℝ) :
    (loc → ℝ) →L[ℝ] ℝ :=
  (2 : ℝ) • ∑ i : loc, (alsReducedMatrix K Xne *ᵥ c - alsReducedRHS Xne b) i •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : loc ↦ ℝ) i

/-- Definitional unfolding of `alsLocalDerivCLM`. -/
theorem alsLocalDerivCLM_def (K : Matrix N N ℝ) (Xne : Matrix N loc ℝ) (b : N → ℝ) (c : loc → ℝ) :
    alsLocalDerivCLM K Xne b c =
      (2 : ℝ) • ∑ i : loc, (alsReducedMatrix K Xne *ᵥ c - alsReducedRHS Xne b) i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : loc ↦ ℝ) i := by rfl

@[simp, grind =] theorem alsLocalDerivCLM_apply (K : Matrix N N ℝ) (Xne : Matrix N loc ℝ)
    (b : N → ℝ) (c h : loc → ℝ) :
    alsLocalDerivCLM K Xne b c h =
      2 * ((alsReducedMatrix K Xne *ᵥ c - alsReducedRHS Xne b) ⬝ᵥ h) := by
  simp [alsLocalDerivCLM_def, dotProduct]

/-- Exact Fréchet derivative of `c ↦ alsEnergy K b (Xne *ᵥ c)` for symmetric `K`. -/
theorem hasFDerivAt_alsEnergy_mulVec {K : Matrix N N ℝ} (hK : K.IsSymm) (Xne : Matrix N loc ℝ)
    (b : N → ℝ) (c : loc → ℝ) :
    HasFDerivAt (fun x : loc → ℝ ↦ alsEnergy K b (Xne *ᵥ x)) (alsLocalDerivCLM K Xne b c) c := by
  let M := alsReducedMatrix K Xne
  let d := alsReducedRHS Xne b
  let π : loc → (loc → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : loc ↦ ℝ) k
  have hMsymm : M.IsSymm := isSymm_alsReducedMatrix hK Xne
  have hproj : ∀ i : loc, HasFDerivAt (fun x : loc → ℝ ↦ x i) (π i) c := fun i ↦ (π i).hasFDerivAt
  have hsum1 := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
    HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ (hproj i).mul ((hproj j).const_mul (M i j))
  have hsum2 := (HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
    (hproj i).mul_const (d i)).const_mul (2 : ℝ)
  refine ((hsum1.sub hsum2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
  · rw [alsEnergy_mulVec, alsEnergy_def]
    simp [M, d, dotProduct, mulVec, Finset.mul_sum, Finset.sum_apply]
  · ext h
    simp only [π, sub_apply, sum_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, alsLocalDerivCLM_apply, Finset.sum_add_distrib]
    have hswap : ∑ x : loc, ∑ x_1 : loc, c x * (M x x_1 * h x_1) =
        ∑ i : loc, ∑ j : loc, M i j * c j * h i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hMsymm.apply j i]; ring
    have hq1 : ∑ x : loc, ∑ x_1 : loc, M x x_1 * c x_1 * h x = ∑ i : loc, (M *ᵥ c) i * h i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [mulVec, dotProduct, Finset.sum_mul]
    rw [hswap, hq1]
    simp only [M, d, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring

/-- Evaluation of `fderiv ℝ (fun x ↦ alsEnergy K b (Xne *ᵥ x)) c` on a perturbation `h`. -/
theorem fderiv_alsEnergy_mulVec_apply {K : Matrix N N ℝ} (hK : K.IsSymm) (Xne : Matrix N loc ℝ)
    (b : N → ℝ) (c h : loc → ℝ) :
    fderiv ℝ (fun x : loc → ℝ ↦ alsEnergy K b (Xne *ᵥ x)) c h =
      2 * ((alsReducedMatrix K Xne *ᵥ c - alsReducedRHS Xne b) ⬝ᵥ h) := by
  rw [(hasFDerivAt_alsEnergy_mulVec hK Xne b c).fderiv, alsLocalDerivCLM_apply]

/-- Stationary-point characterization: `fderiv ℝ (fun x ↦ alsEnergy K b (Xne *ᵥ x)) c = 0` iff `c`
solves `(Xneᵀ * K * Xne) *ᵥ c = Xneᵀ *ᵥ b`. -/
theorem fderiv_alsEnergy_mulVec_eq_zero_iff {K : Matrix N N ℝ} (hK : K.IsSymm)
    (Xne : Matrix N loc ℝ) (b : N → ℝ) (c : loc → ℝ) :
    fderiv ℝ (fun x : loc → ℝ ↦ alsEnergy K b (Xne *ᵥ x)) c = 0 ↔
      alsReducedMatrix K Xne *ᵥ c = alsReducedRHS Xne b := by
  rw [(hasFDerivAt_alsEnergy_mulVec hK Xne b c).fderiv]
  let g := alsReducedMatrix K Xne *ᵥ c - alsReducedRHS Xne b
  refine ⟨fun h0 ↦ ?_, fun heq ↦ ContinuousLinearMap.ext fun h ↦ ?_⟩
  · have hg : alsLocalDerivCLM K Xne b c g = 0 := by rw [h0]; rfl
    rw [alsLocalDerivCLM_apply] at hg; have hdot : g ⬝ᵥ g = 0 := by linarith
    have hall : ∀ i ∈ (Finset.univ : Finset loc), g i * g i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (g i)).mp hdot
    exact sub_eq_zero.mp (funext fun i ↦ mul_self_eq_zero.mp (hall i (Finset.mem_univ i)))
  · rw [alsLocalDerivCLM_apply, sub_eq_zero.mpr heq, zero_dotProduct, mul_zero, zero_apply]

/-- Global optimality on the local ALS subspace for positive semidefinite `K`. -/
theorem alsEnergy_mulVec_le_of_alsReducedMatrix_mulVec_eq {K : Matrix N N ℝ} (hK : K.PosSemidef)
    {Xne : Matrix N loc ℝ} {b : N → ℝ} {cOpt : loc → ℝ}
    (hc : alsReducedMatrix K Xne *ᵥ cOpt = alsReducedRHS Xne b) (c : loc → ℝ) :
    alsEnergy K b (Xne *ᵥ cOpt) ≤ alsEnergy K b (Xne *ᵥ c) := by
  have hM : (alsReducedMatrix K Xne).PosSemidef := posSemidef_alsReducedMatrix hK Xne
  rw [alsEnergy_mulVec, alsEnergy_mulVec K Xne b c]
  have hdiff := alsEnergy_sub_eq_mInner hM.isHermitian.isSymm hc c
  have hnn := mInner_self_nonneg hM (cOpt - c); linarith

/-- Unique solvability of the local ALS normal equations for `K.PosDef` and injective `Xne.mulVec`.
-/
theorem alsReducedMatrix_mulVec_eq_iff_of_posDef [DecidableEq loc] {K : Matrix N N ℝ}
    (hK : K.PosDef) {Xne : Matrix N loc ℝ} (hX : Function.Injective Xne.mulVec)
    (b : N → ℝ) (c : loc → ℝ) :
    alsReducedMatrix K Xne *ᵥ c = alsReducedRHS Xne b ↔
      c = (alsReducedMatrix K Xne)⁻¹ *ᵥ alsReducedRHS Xne b :=
  mulVec_eq_iff_eq_inv_mulVec (isUnit_iff_ne_zero.mpr (posDef_alsReducedMatrix hK hX).det_pos.ne')
    c (alsReducedRHS Xne b)

/-- Strict unique global optimality on the local ALS subspace for `K.PosDef` and injective
`Xne.mulVec`. -/
theorem alsEnergy_mulVec_unique_min_of_posDef [DecidableEq loc] {K : Matrix N N ℝ} (hK : K.PosDef)
    {Xne : Matrix N loc ℝ} (hX : Function.Injective Xne.mulVec) (b : N → ℝ) (c : loc → ℝ) :
    alsEnergy K b (Xne *ᵥ ((alsReducedMatrix K Xne)⁻¹ *ᵥ alsReducedRHS Xne b)) ≤
        alsEnergy K b (Xne *ᵥ c) ∧
      (alsEnergy K b (Xne *ᵥ c) =
          alsEnergy K b (Xne *ᵥ ((alsReducedMatrix K Xne)⁻¹ *ᵥ alsReducedRHS Xne b)) ↔
        c = (alsReducedMatrix K Xne)⁻¹ *ᵥ alsReducedRHS Xne b) := by
  have hM : (alsReducedMatrix K Xne).PosDef := posDef_alsReducedMatrix hK hX
  rw [alsEnergy_mulVec, alsEnergy_mulVec K Xne b c]
  exact ⟨alsEnergy_inv_mulVec_le hM (alsReducedRHS Xne b) c,
    alsEnergy_eq_inv_mulVec_iff hM (alsReducedRHS Xne b) c⟩

end LocalALS

/-- Monotonic ALS core-sweep descent when `K` is positive semidefinite. -/
theorem alsEnergy_ttUpdateCore_le {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    {K : Matrix ((q : Fin d) → Fin (n q)) ((q : Fin d) → Fin (n q)) ℝ} (hK : K.PosSemidef)
    (T : TensorTrain.TTDecomposition d n r ℝ) (p : Fin d)
    (b : ((q : Fin d) → Fin (n q)) → ℝ)
    {cOpt : Fin (r p.castSucc) × Fin (n p) × Fin (r p.succ) → ℝ}
    (hc : alsReducedMatrix K (ttFrameMatrix T p) *ᵥ cOpt =
      alsReducedRHS (ttFrameMatrix T p) b) :
    alsEnergy K b (ttUpdateCore T p cOpt).eval ≤ alsEnergy K b T.eval := by
  rw [eval_ttUpdateCore, eval_eq_ttFrameMatrix_mulVec T p]
  exact alsEnergy_mulVec_le_of_alsReducedMatrix_mulVec_eq hK hc (ttVecCore T p)

end ALSOptimality

section PreconditionedMisfitHessian

variable {nx ny : Type*}

/-- Symmetry of `allAtOnceInit nt τ ℳ 𝒦` when `ℳ` and `𝒦` are symmetric. -/
theorem isSymm_allAtOnceInit (nt : ℕ) (τ : ℝ) {ℳ 𝒦 : Matrix nx nx ℝ}
    (hℳ : ℳ.IsSymm) (h𝒦 : 𝒦.IsSymm) : (allAtOnceInit nt τ ℳ 𝒦).IsSymm := by
  ext ⟨s, i⟩ ⟨r, j⟩; simp [allAtOnceInit_apply, h𝒦.apply j i, hℳ.apply j i, and_comm]

/-- All-at-once Kronecker factorization of the prior-preconditioned misfit Hessian
$\hat{\Gamma}_{\mathrm{prior}}^{\mathsf{T} / 2} \mathcal{H}_{\mathrm{misfit}}
\hat{\Gamma}_{\mathrm{prior}}^{1 / 2}$ into transpose-paired space-time operators and
`laplacianPriorSqrt`. -/
theorem preconditionedMisfitHessian_allAtOnce_eq [Fintype nx] [DecidableEq nx]
    [Fintype ny] [DecidableEq ny] (nt : ℕ) (τ : ℝ) {ℳ 𝒦 : Matrix nx nx ℝ}
    (hℳ : ℳ.IsSymm) (h𝒦 : 𝒦.IsSymm) (C : Matrix ny nx ℝ)
    (Γnoise : Matrix (Fin (nt + 1) × ny) (Fin (nt + 1) × ny) ℝ)
    (Kprior Mprior : Matrix nx nx ℝ) (a b : ℝ) :
    (laplacianPriorSqrt Kprior Mprior a b)ᵀ *
        misfitHessian (allAtOnceLinearParamToObs nt τ ℳ 𝒦 C) Γnoise *
        laplacianPriorSqrt Kprior Mprior a b =
      (laplacianPriorSqrt Kprior Mprior a b)ᵀ *
        ((initBlockEmbed nt nx)ᵀ * allAtOnceInit nt τ ℳ 𝒦 *
          ((allAtOnceStiffness nt τ ℳ 𝒦)ᵀ)⁻¹ * (allAtOnceObs nt C)ᵀ) *
        Γnoise⁻¹ *
        (allAtOnceObs nt C * (allAtOnceStiffness nt τ ℳ 𝒦)⁻¹ *
          allAtOnceInit nt τ ℳ 𝒦 * initBlockEmbed nt nx) *
        laplacianPriorSqrt Kprior Mprior a b := by
  have hF : (allAtOnceLinearParamToObs nt τ ℳ 𝒦 C)ᵀ =
      (initBlockEmbed nt nx)ᵀ * allAtOnceInit nt τ ℳ 𝒦 *
        ((allAtOnceStiffness nt τ ℳ 𝒦)ᵀ)⁻¹ * (allAtOnceObs nt C)ᵀ := by
    rw [allAtOnceLinearParamToObs_def, transpose_mul, transpose_mul, transpose_mul,
      (isSymm_allAtOnceInit nt τ hℳ h𝒦).eq, transpose_nonsing_inv]
    simp only [Matrix.mul_assoc]
  rw [misfitHessian_def, hF, allAtOnceLinearParamToObs_def]
  simp only [Matrix.mul_assoc]

end PreconditionedMisfitHessian

end Papers.arxiv_2306_12736
