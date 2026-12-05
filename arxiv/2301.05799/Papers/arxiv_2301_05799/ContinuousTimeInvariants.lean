module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, "An Accelerated Lyapunov
   Function for Polyak's Heavy-Ball on Convex Quadratics", arXiv:2301.05799 (v1),
   https://arxiv.org/abs/2301.05799. Original paper copyright (c) 2023 Antonio Orvieto, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2301_05799.ContinuousTimeLyapunov

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Continuous-Time Optimization ODEs, Oscillator Equivalence, and Accelerated Rates

Continuous-time gradient and accelerated gradient differential equations (`GD-ODE`, `AGD-ODE`,
`AGD-ODE2`), global forward existence on `Set.Ici t₀` under Lipschitz gradients, the exact
harmonic-oscillator change of variables `u(t) = t • (q(t) - qStar)`, the Su–Boyd–Candès
Lyapunov proposition (`O(1/t^2)` rate), and unconditional `Fin 2` joint-hypothesis witnesses for
Antonio Orvieto, *An Accelerated Lyapunov Function for Polyak's Heavy-Ball on Convex Quadratics*
(`arXiv:2301.05799v1`), Section 1 and Section 2.1 (building on the continuous-time Lyapunov and
pendulum energy theory in `Papers.arxiv_2301_05799.ContinuousTimeLyapunov`).

## Main declarations

* **`GD-ODE` and `AGD-ODE` predicates and global existence**:
  `Papers.arxiv_2301_05799.IsGDODESolOn`, `Papers.arxiv_2301_05799.IsAGDODESolOn`,
  `Papers.arxiv_2301_05799.IsAGDODE2SolOn`,
  `Papers.arxiv_2301_05799.isAGDODE2SolOn_iff_isAGDODESolOn`,
  `Papers.arxiv_2301_05799.agdODEField`,
  `Papers.arxiv_2301_05799.exists_isAGDODESolOn_Ici_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_05799.exists_isGDODESolOn_Ici_of_hasLipschitzGrad`.
* **`GD-ODE` Lyapunov function and `O(1/t)` rate**:
  `Papers.arxiv_2301_05799.gdODELyapunov`,
  `Papers.arxiv_2301_05799.hasDerivWithinAt_gdODELyapunov`,
  `Papers.arxiv_2301_05799.hasDerivWithinAt_gdODELyapunov_nonpos`,
  `Papers.arxiv_2301_05799.gdODELyapunov_antitoneOn`,
  `Papers.arxiv_2301_05799.sub_le_div_of_isGDODESolOn`,
  `Papers.arxiv_2301_05799.sub_le_norm_sq_div_two_mul_of_isGDODESolOn`.
* **`AGD-ODE2` harmonic-oscillator equivalence and quadratic `O(1/t^2)` rate**:
  `Papers.arxiv_2301_05799.isAGDODE2SolOn_quadObj_iff_isHarmonicOscillatorSolOn_of_subset_Ioi`,
  `Papers.arxiv_2301_05799.isAGDODE2SolOn_quadObj_iff_isHarmonicOscillatorSolOn_of_isOpen`,
  `Papers.arxiv_2301_05799.isAGDODE2SolOn_quadObj_iff_isHarmonicOscillatorSolOn_Ioi`,
  `Papers.arxiv_2301_05799.isAGDODE2SolOn_quadObj_iff_isHarmonicOscillatorSolOn_Ici`,
  `Papers.arxiv_2301_05799.hasDerivWithinAt_suBoydLyapunov_quadObj_two`,
  `Papers.arxiv_2301_05799.suBoydLyapunov_quadObj_two_eq_of_isAGDODE2SolOn`,
  `Papers.arxiv_2301_05799.quadObj_sub_fStar_le_of_isAGDODE2SolOn`,
  `Papers.arxiv_2301_05799.quadObj_sub_fStar_le_norm_sq_div_two_mul_sq_of_isAGDODE2SolOn`.
* **Su–Boyd–Candès Proposition (`O(1/t^2)` rate for general convex differentiable objectives)**:
  `Papers.arxiv_2301_05799.hasDerivWithinAt_suBoydLyapunov`,
  `Papers.arxiv_2301_05799.hasDerivWithinAt_suBoydLyapunov_nonpos`,
  `Papers.arxiv_2301_05799.suBoydLyapunov_antitoneOn`,
  `Papers.arxiv_2301_05799.sub_le_suBoydLyapunov_div_two_mul_sq`,
  `Papers.arxiv_2301_05799.sub_le_suBoydLyapunov_div_two_mul_sq_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_05799.sub_le_sq_mul_norm_sq_div_two_mul_sq_of_tendsto_zero`.
* **Non-degenerate `Fin 2` joint-hypothesis witnesses**:
  `Papers.arxiv_2301_05799.exists_gdODE_rate_witness_fin_two`,
  `Papers.arxiv_2301_05799.exists_agdODE_rate_witness_fin_two`,
  `Papers.arxiv_2301_05799.exists_agdODE2_quadObj_rate_witness_fin_two`.

## Source correspondence

From `main.tex`:

* Section 1 (`lines 67–76`): `\tag{\texttt{GD-ODE}}`, `\tag{\texttt{AGD-ODE}}`, and `O(1/t)` rate
  of `GD-ODE`.
* Section 2.1 (`\label{sec:quadratic_invariants_cont}`, `lines 160–219`):
  `\tag{\texttt{AGD-ODE}2}`, change of variables `u(t) = t (q(t) - q*)` to `u'' = -A u`, and
  Su–Boyd–Candès Proposition.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_05799

open Filter Function Matrix Metric Set Topology
open scoped InnerProductSpace

/-! ### Continuous-Time Gradient and Accelerated Gradient ODEs -/

section ContinuousOptimizationODEs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Solution predicate for the continuous-time gradient descent ODE `q'(t) + gradient f (q t) = 0`
within a time set `S ⊆ ℝ`. -/
def IsGDODESolOn (S : Set ℝ) (f : E → ℝ) (q : ℝ → E) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt q (-gradient f (q t)) S t

/-- Defining formula for `IsGDODESolOn`. -/
theorem isGDODESolOn_def (S : Set ℝ) (f : E → ℝ) (q : ℝ → E) :
    IsGDODESolOn S f q = (∀ t ∈ S, HasDerivWithinAt q (-gradient f (q t)) S t) := by
  unfold IsGDODESolOn; rfl

@[simp, grind =]
theorem isGDODESolOn_iff {S : Set ℝ} {f : E → ℝ} {q : ℝ → E} :
    IsGDODESolOn S f q ↔ ∀ t ∈ S, HasDerivWithinAt q (-gradient f (q t)) S t := by
  rw [isGDODESolOn_def]

/-- Solution predicate for the continuous-time accelerated gradient descent ODE
`q''(t) + (r / t) • q'(t) + gradient f (q t) = 0` in first-order form `(q, dq)` within `S ⊆ ℝ`. -/
def IsAGDODESolOn (S : Set ℝ) (r : ℝ) (f : E → ℝ) (q dq : ℝ → E) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt q (dq t) S t ∧
    HasDerivWithinAt dq (-(r / t) • dq t - gradient f (q t)) S t

/-- Defining formula for `IsAGDODESolOn`. -/
theorem isAGDODESolOn_def (S : Set ℝ) (r : ℝ) (f : E → ℝ) (q dq : ℝ → E) :
    IsAGDODESolOn S r f q dq =
      (∀ t ∈ S, HasDerivWithinAt q (dq t) S t ∧
        HasDerivWithinAt dq (-(r / t) • dq t - gradient f (q t)) S t) := by
  unfold IsAGDODESolOn; rfl

@[simp, grind =]
theorem isAGDODESolOn_iff {S : Set ℝ} {r : ℝ} {f : E → ℝ} {q dq : ℝ → E} :
    IsAGDODESolOn S r f q dq ↔
      ∀ t ∈ S, HasDerivWithinAt q (dq t) S t ∧
        HasDerivWithinAt dq (-(r / t) • dq t - gradient f (q t)) S t := by
  rw [isAGDODESolOn_def]

/-- Solution predicate for `AGD-ODE2`, the `r = 2` specialization
`q''(t) + (2 / t) • q'(t) + gradient f (q t) = 0` within `S ⊆ ℝ`. -/
def IsAGDODE2SolOn (S : Set ℝ) (f : E → ℝ) (q dq : ℝ → E) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt q (dq t) S t ∧
    HasDerivWithinAt dq (-(2 / t) • dq t - gradient f (q t)) S t

/-- Defining formula for `IsAGDODE2SolOn`. -/
theorem isAGDODE2SolOn_def (S : Set ℝ) (f : E → ℝ) (q dq : ℝ → E) :
    IsAGDODE2SolOn S f q dq =
      (∀ t ∈ S, HasDerivWithinAt q (dq t) S t ∧
        HasDerivWithinAt dq (-(2 / t) • dq t - gradient f (q t)) S t) := by
  unfold IsAGDODE2SolOn; rfl

@[simp, grind =]
theorem isAGDODE2SolOn_iff {S : Set ℝ} {f : E → ℝ} {q dq : ℝ → E} :
    IsAGDODE2SolOn S f q dq ↔
      ∀ t ∈ S, HasDerivWithinAt q (dq t) S t ∧
        HasDerivWithinAt dq (-(2 / t) • dq t - gradient f (q t)) S t := by
  rw [isAGDODE2SolOn_def]

/-- `IsAGDODE2SolOn` coincides with `IsAGDODESolOn` at friction parameter `r = 2`. -/
theorem isAGDODE2SolOn_iff_isAGDODESolOn (S : Set ℝ) (f : E → ℝ) (q dq : ℝ → E) :
    IsAGDODE2SolOn S f q dq ↔ IsAGDODESolOn S 2 f q dq := by
  rw [isAGDODE2SolOn_iff, isAGDODESolOn_iff]

/-- First-order phase-space vector field `(q, dq) ↦ (dq, -(r / t) • dq - gradient f q)` on `E × E`
associated with `AGD-ODE`. -/
def agdODEField (r : ℝ) (f : E → ℝ) (t : ℝ) (z : E × E) : E × E :=
  (z.2, -(r / t) • z.2 - gradient f z.1)

/-- Defining formula for `agdODEField`. -/
theorem agdODEField_def (r : ℝ) (f : E → ℝ) (t : ℝ) (z : E × E) :
    agdODEField r f t z = (z.2, -(r / t) • z.2 - gradient f z.1) := by
  unfold agdODEField; rfl

@[simp, grind =]
theorem agdODEField_apply (r : ℝ) (f : E → ℝ) (t : ℝ) (z : E × E) :
    agdODEField r f t z = (z.2, -(r / t) • z.2 - gradient f z.1) := by
  rw [agdODEField_def]

/-- **Global forward existence of classical `AGD-ODE` trajectories on `Set.Ici t₀`**: when `f` has
`L`-Lipschitz gradient (`TauCeti.HasLipschitzGrad L f (gradient f)`), for any `t₀ > 0` and any
initial state `(q₀, dq₀) : E × E`, clamping time to `max t t₀ ≥ t₀` yields a global flow whose
restriction to `Set.Ici t₀` solves `IsAGDODESolOn (Set.Ici t₀) r f q dq` with
`(q t₀, dq t₀) = (q₀, dq₀)`. -/
theorem exists_isAGDODESolOn_Ici_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (r : ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (q₀ dq₀ : E) :
    ∃ q dq : ℝ → E, ContinuousOn q (Ici t₀) ∧ ContinuousOn dq (Ici t₀) ∧
      q t₀ = q₀ ∧ dq t₀ = dq₀ ∧ IsAGDODESolOn (Ici t₀) r f q dq := by
  let G : ℝ → E × E → E × E := fun t z ↦ agdODEField r f (max t t₀) z
  have hG_cont : Continuous (uncurry G) := by
    have hmax_ne : ∀ p : ℝ × (E × E), max p.1 t₀ ≠ 0 :=
      fun p ↦ (ht₀.trans_le (le_max_right _ _)).ne'
    have hinv : Continuous (fun p : ℝ × (E × E) ↦ -(r / max p.1 t₀)) :=
      (continuous_const.div (continuous_fst.max continuous_const) hmax_ne).neg
    have hgrad : Continuous (fun p : ℝ × (E × E) ↦ gradient f p.2.1) :=
      hf.continuous_grad.comp (continuous_fst.comp continuous_snd)
    have hsnd : Continuous (fun p : ℝ × (E × E) ↦ p.2.2) := continuous_snd.comp continuous_snd
    exact hsnd.prodMk ((hinv.smul hsnd).sub hgrad)
  let K : ℝ := 1 + |r| / t₀ + L
  have hG_lip : ∀ t : ℝ, ∀ x y : E × E, ‖G t x - G t y‖ ≤ K * ‖x - y‖ := by
    intro t x y
    let τ : ℝ := max t t₀
    have hτ_ge : t₀ ≤ τ := le_max_right t t₀
    have hrt : |-(r / τ)| ≤ |r| / t₀ := by
      rw [abs_neg, abs_div, abs_of_pos (ht₀.trans_le hτ_ge)]
      exact div_le_div_of_nonneg_left (abs_nonneg r) ht₀ hτ_ge
    have hsplit : (-(r / τ) • x.2 - gradient f x.1) - (-(r / τ) • y.2 - gradient f y.1) =
        (-(r / τ)) • (x.2 - y.2) - (gradient f x.1 - gradient f y.1) := by rw [smul_sub]; abel
    have h2 : ‖(-(r / τ) • x.2 - gradient f x.1) - (-(r / τ) • y.2 - gradient f y.1)‖ ≤
        (|r| / t₀ + L) * ‖x - y‖ := by
      rw [hsplit]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |-(r / τ)| * ‖x.2 - y.2‖ ≤ |r| / t₀ * ‖x - y‖ :=
        mul_le_mul hrt (norm_snd_le (x - y)) (norm_nonneg _) (by positivity)
      have h2' := (hf.lipschitz x.1 y.1).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (x - y)) hf.nonneg)
      linarith
    refine max_le ((norm_snd_le (x - y)).trans (le_mul_of_one_le_left (norm_nonneg _) ?_))
      (h2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    · dsimp [K]; linarith [div_nonneg (abs_nonneg r) ht₀.le, hf.nonneg]
    · dsimp [K]; linarith
  let γ := ODE.nonautFlowGlobal G t₀ (q₀, dq₀)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (G t (γ t)) t :=
    ODE.hasDerivAt_nonautFlowGlobal hG_cont hG_lip t₀ (q₀, dq₀)
  have hγ_init : γ t₀ = (q₀, dq₀) := ODE.nonautFlowGlobal_init G t₀ (q₀, dq₀)
  refine ⟨fun t ↦ (γ t).1, fun t ↦ (γ t).2,
    fun t _ ↦ ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t
      (hγ_deriv t)).continuousAt.continuousWithinAt,
    fun t _ ↦ ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t
      (hγ_deriv t)).continuousAt.continuousWithinAt,
    congrArg Prod.fst hγ_init, congrArg Prod.snd hγ_init, isAGDODESolOn_iff.mpr fun t ht ↦ ?_⟩
  have hd : HasDerivWithinAt γ (G t (γ t)) (Ici t₀) t := (hγ_deriv t).hasDerivWithinAt
  have hG_eq : G t (γ t) = ((γ t).2, -(r / t) • (γ t).2 - gradient f (γ t).1) := by
    simp [G, max_eq_left ht]
  rw [hG_eq] at hd
  exact ⟨by simpa [Function.comp_def] using
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t hd,
    by simpa [Function.comp_def] using
      (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t hd⟩

/-- **Existence of global forward `GD-ODE` trajectories**: when `f` has `L`-Lipschitz gradient
(`TauCeti.HasLipschitzGrad L f (gradient f)`), for any `q₀ : E`, `ODE.nonautFlowGlobal` yields a
classical `IsGDODESolOn (Set.Ici 0) f q` trajectory with `q 0 = q₀`. -/
theorem exists_isGDODESolOn_Ici_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (q₀ : E) :
    ∃ q : ℝ → E, ContinuousOn q (Ici 0) ∧ q 0 = q₀ ∧ IsGDODESolOn (Ici 0) f q := by
  let F : ℝ → E → E := fun _ x ↦ -gradient f x
  have hF_cont : Continuous (uncurry F) := (hf.continuous_grad.comp continuous_snd).neg
  have hF_lip : ∀ _ : ℝ, ∀ x y : E, ‖F 0 x - F 0 y‖ ≤ L * ‖x - y‖ := fun _ x y ↦ by
    dsimp [F]
    rw [neg_sub_neg, norm_sub_rev]
    exact hf.lipschitz x y
  let q := ODE.nonautFlowGlobal F 0 q₀
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (-gradient f (q t)) t :=
    ODE.hasDerivAt_nonautFlowGlobal hF_cont hF_lip 0 q₀
  exact ⟨q, fun t _ ↦ (hq_deriv t).continuousAt.continuousWithinAt,
    ODE.nonautFlowGlobal_init F 0 q₀,
    isGDODESolOn_iff.mpr fun t _ ↦ (hq_deriv t).hasDerivWithinAt⟩

end ContinuousOptimizationODEs

/-! ### `GD-ODE` Lyapunov Function and `O(1/t)` Rate -/

section GDODELyapunovDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Standard continuous-time gradient-descent Lyapunov function
`V_GD(t) = t * (f q - fStar) + (1 / 2) * ‖q - qStar‖ ^ 2`. -/
def gdODELyapunov (f : E → ℝ) (qStar : E) (fStar t : ℝ) (q : E) : ℝ :=
  t * (f q - fStar) + (1 / 2 : ℝ) * ‖q - qStar‖ ^ 2

/-- Defining formula for `gdODELyapunov`. -/
theorem gdODELyapunov_def (f : E → ℝ) (qStar : E) (fStar t : ℝ) (q : E) :
    gdODELyapunov f qStar fStar t q = t * (f q - fStar) + (1 / 2 : ℝ) * ‖q - qStar‖ ^ 2 := by
  unfold gdODELyapunov; rfl

@[simp, grind =]
theorem gdODELyapunov_apply (f : E → ℝ) (qStar : E) (fStar t : ℝ) (q : E) :
    gdODELyapunov f qStar fStar t q = t * (f q - fStar) + (1 / 2 : ℝ) * ‖q - qStar‖ ^ 2 := by
  rw [gdODELyapunov_def]

end GDODELyapunovDefs

section GDODERate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasFDerivAt_innerSL_gradient {f : E → ℝ} (hf : Differentiable ℝ f) (x : E) :
    HasFDerivAt f (innerSL ℝ (gradient f x)) x := by
  have hg : HasGradientAt f (gradient f x) x := (hf x).hasGradientAt
  have hdual : InnerProductSpace.toDual ℝ E (gradient f x) = innerSL ℝ (gradient f x) := by
    ext w; simp
  rwa [hasGradientAt_iff_hasFDerivAt, hdual] at hg

/-- Exact time derivative of `gdODELyapunov` along any `IsGDODESolOn` trajectory of a
differentiable objective `f`:
`d/dt V_GD(t) = (f (q t) - fStar + ⟪gradient f (q t), qStar - q t⟫_ℝ) - t * ‖gradient f (q t)‖ ^ 2`.
-/
theorem hasDerivWithinAt_gdODELyapunov {S : Set ℝ} {f : E → ℝ} (hf : Differentiable ℝ f)
    {q : ℝ → E} (hq : IsGDODESolOn S f q) (qStar : E) (fStar : ℝ) {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt (fun s ↦ gdODELyapunov f qStar fStar s (q s))
      ((f (q t) - fStar + ⟪gradient f (q t), qStar - q t⟫_ℝ) - t * ‖gradient f (q t)‖ ^ 2)
      S t := by
  have hqt : HasDerivWithinAt q (-gradient f (q t)) S t := hq t ht
  have hf_comp : HasDerivWithinAt (fun s ↦ f (q s) - fStar) (-‖gradient f (q t)‖ ^ 2) S t := by
    refine (((hasFDerivAt_innerSL_gradient hf (q t)).comp_hasDerivWithinAt t
      hqt).sub_const fStar).congr_deriv ?_
    simp
  have hnorm : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ‖q s - qStar‖ ^ 2)
      ⟪gradient f (q t), qStar - q t⟫_ℝ S t := by
    refine (((hqt.sub_const qStar).norm_sq).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    have hinner : -⟪q t - qStar, gradient f (q t)⟫_ℝ = ⟪gradient f (q t), qStar - q t⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_right, neg_sub]
    rw [inner_neg_right, hinner]
    ring
  refine (((hasDerivWithinAt_id t S).mul hf_comp).add hnorm).congr_deriv ?_
  rw [id_eq]
  ring

/-- Nonpositivity of the derivative of `gdODELyapunov` along `IsGDODESolOn` for convex
differentiable `f` on `S ⊆ Set.Ici 0`. -/
theorem hasDerivWithinAt_gdODELyapunov_nonpos {S : Set ℝ} (hS : S ⊆ Ici 0) {f : E → ℝ}
    (hconv : ConvexOn ℝ univ f) (hf : Differentiable ℝ f) {q : ℝ → E}
    (hq : IsGDODESolOn S f q) (qStar : E) {t : ℝ} (ht : t ∈ S) :
    ∃ d ≤ 0, HasDerivWithinAt (fun s ↦ gdODELyapunov f qStar (f qStar) s (q s)) d S t :=
  ⟨_, by
    have hsupp := hconv.add_inner_le_of_hasFDerivAt (hasFDerivAt_innerSL_gradient hf (q t)) qStar
    linarith [mul_nonneg (hS ht) (sq_nonneg ‖gradient f (q t)‖)],
    hasDerivWithinAt_gdODELyapunov hf hq qStar (f qStar) ht⟩

/-- Monotone nonincrease (`AntitoneOn`) of `gdODELyapunov` along `IsGDODESolOn` on any convex
subset `S ⊆ Set.Ici 0` for convex differentiable `f`. -/
theorem gdODELyapunov_antitoneOn {S : Set ℝ} (hSc : Convex ℝ S) (hS : S ⊆ Ici 0) {f : E → ℝ}
    (hconv : ConvexOn ℝ univ f) (hf : Differentiable ℝ f) {q : ℝ → E}
    (hq : IsGDODESolOn S f q) (qStar : E) :
    AntitoneOn (fun s ↦ gdODELyapunov f qStar (f qStar) s (q s)) S :=
  antitoneOn_of_hasDerivWithinAt_nonpos_convex hSc
    (fun s hs ↦ hasDerivWithinAt_gdODELyapunov hf hq qStar (f qStar) hs) fun s hs ↦ by
      have hsupp := hconv.add_inner_le_of_hasFDerivAt (hasFDerivAt_innerSL_gradient hf (q s)) qStar
      linarith [mul_nonneg (hS hs) (sq_nonneg ‖gradient f (q s)‖)]

/-- **`O(1/t)` suboptimality decay of `GD-ODE` from `t₀ ≥ 0`**: for convex differentiable `f` and
any solution `q` of `IsGDODESolOn (Set.Ici t₀) f q` with `0 ≤ t₀ < t`,
`f (q t) - f qStar ≤ (t₀ * (f (q t₀) - f qStar) + (1 / 2) * ‖q t₀ - qStar‖ ^ 2) / t`. -/
theorem sub_le_div_of_isGDODESolOn {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hf : Differentiable ℝ f) {q : ℝ → E} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hq : IsGDODESolOn (Ici t₀) f q) (qStar : E) {t : ℝ} (ht : t₀ < t) :
    f (q t) - f qStar ≤
      (t₀ * (f (q t₀) - f qStar) + (1 / 2 : ℝ) * ‖q t₀ - qStar‖ ^ 2) / t := by
  have hle : gdODELyapunov f qStar (f qStar) t (q t) ≤
      gdODELyapunov f qStar (f qStar) t₀ (q t₀) :=
    gdODELyapunov_antitoneOn (convex_Ici t₀) (Ici_subset_Ici.mpr ht₀) hconv hf hq qStar
      le_rfl ht.le ht.le
  rw [gdODELyapunov_apply, gdODELyapunov_apply] at hle
  rw [le_div_iff₀ (ht₀.trans_lt ht), mul_comm]
  linarith [sq_nonneg ‖q t - qStar‖]

/-- **`O(1/t)` suboptimality decay of `GD-ODE` from `t₀ = 0`**: for convex differentiable `f` and
any solution `q` of `IsGDODESolOn (Set.Ici 0) f q`,
`f (q t) - f qStar ≤ ‖q 0 - qStar‖ ^ 2 / (2 * t)` for every `t > 0`. -/
theorem sub_le_norm_sq_div_two_mul_of_isGDODESolOn {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hf : Differentiable ℝ f) {q : ℝ → E} (hq : IsGDODESolOn (Ici 0) f q) (qStar : E)
    {t : ℝ} (ht : 0 < t) :
    f (q t) - f qStar ≤ ‖q 0 - qStar‖ ^ 2 / (2 * t) :=
  (sub_le_div_of_isGDODESolOn hconv hf le_rfl hq qStar ht).trans_eq (by ring)

end GDODERate

/-! ### `AGD-ODE2` Harmonic Oscillator Equivalence and Quadratic `O(1/t^2)` Rate -/

section HarmonicOscillatorAndQuadraticRate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Exact change-of-variables equivalence (`u(t) = t • (q(t) - qStar)`) on subsets of `(0, ∞)`**:
for symmetric `A` and any `S ⊆ Set.Ioi 0`, `(q, dq)` solves `AGD-ODE2` for `quadObj A qStar fStar`
on `S` if and only if `u(t) = t • (q(t) - qStar)` and `du(t) = t • dq(t) + (q(t) - qStar)` solve
`u'' = -A u` on `S`. -/
theorem isAGDODE2SolOn_quadObj_iff_isHarmonicOscillatorSolOn_of_subset_Ioi {S : Set ℝ}
    (hS : S ⊆ Ioi 0) {A : Matrix ι ι ℝ} (hA : A.IsSymm) (qStar : EuclideanSpace ℝ ι)
    (fStar : ℝ) (q dq : ℝ → EuclideanSpace ℝ ι) :
    IsAGDODE2SolOn S (quadObj A qStar fStar) q dq ↔
      IsHarmonicOscillatorSolOn S A (fun t ↦ t • (q t - qStar))
        (fun t ↦ t • dq t + (q t - qStar)) := by
  rw [isAGDODE2SolOn_iff, isHarmonicOscillatorSolOn_iff]
  refine forall₂_congr fun t ht ↦ ?_
  have ht_ne : t ≠ 0 := (hS ht).ne'
  constructor
  · rintro ⟨hq, hdq⟩
    have hq_sub : HasDerivWithinAt (fun s ↦ q s - qStar) (dq t) S t := hq.sub_const qStar
    refine ⟨((hasDerivWithinAt_id t S).smul hq_sub).congr_deriv (by rw [id_eq, one_smul, add_comm]),
      ?_⟩
    refine (((hasDerivWithinAt_id t S).smul hdq).add hq_sub).congr_deriv ?_
    rw [id_eq, gradient_quadObj hA, one_smul, smul_sub, smul_smul,
      mul_neg, mul_div_cancel₀ _ ht_ne, neg_smul, map_smul, two_smul]
    abel
  · rintro ⟨hu, hdu⟩
    have hinv : HasDerivWithinAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) S t :=
      (hasDerivAt_inv ht_ne).hasDerivWithinAt
    have hq_sub : HasDerivWithinAt (fun s ↦ s⁻¹ • (s • (q s - qStar))) (dq t) S t := by
      refine (hinv.smul hu).congr_deriv ?_
      rw [smul_add, smul_smul, inv_mul_cancel₀ ht_ne, one_smul, smul_smul,
        show -(t ^ 2)⁻¹ * t = -t⁻¹ by field_simp [ht_ne], neg_smul]
      abel
    have hq : HasDerivWithinAt q (dq t) S t := by
      have hcongr : ∀ s ∈ S, q s = s⁻¹ • (s • (q s - qStar)) + qStar := fun s hs ↦ by
        rw [smul_smul, inv_mul_cancel₀ (hS hs).ne', one_smul, sub_add_cancel]
      exact (hq_sub.add_const qStar).congr hcongr (hcongr t ht)
    have htdq' : HasDerivWithinAt (fun s ↦ s • dq s)
        (-A.toEuclideanLin (t • (q t - qStar)) - dq t) S t :=
      (hdu.sub (hq.sub_const qStar)).congr (fun _ _ ↦ (add_sub_cancel_right _ _).symm)
        (add_sub_cancel_right _ _).symm
    have hdq_raw : HasDerivWithinAt (fun s ↦ s⁻¹ • (s • dq s))
        (-(2 / t) • dq t - gradient (quadObj A qStar fStar) (q t)) S t := by
      refine (hinv.smul htdq').congr_deriv ?_
      rw [gradient_quadObj hA, map_smul, smul_sub, smul_neg, smul_smul, smul_smul,
        inv_mul_cancel₀ ht_ne, one_smul, show -(t ^ 2)⁻¹ * t = -t⁻¹ by field_simp [ht_ne],
        show -(2 / t) = -t⁻¹ - t⁻¹ by field_simp [ht_ne]; ring, sub_smul, neg_smul]
      abel
    refine ⟨hq, hdq_raw.congr (fun s hs ↦ ?_) ?_⟩
    · rw [smul_smul, inv_mul_cancel₀ (hS hs).ne', one_smul]
    · rw [smul_smul, inv_mul_cancel₀ ht_ne, one_smul]

/-- **Change-of-variables equivalence on any open subset `S ⊆ Set.Ioi 0`** between `AGD-ODE2` on
`quadObj A qStar fStar` and the harmonic oscillator `u'' = -A u`. -/
theorem isAGDODE2SolOn_quadObj_iff_isHarmonicOscillatorSolOn_of_isOpen {S : Set ℝ}
    (hOpen : IsOpen S) (hS : S ⊆ Ioi 0) {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) (q dq : ℝ → EuclideanSpace ℝ ι) :
    IsAGDODE2SolOn S (quadObj A qStar fStar) q dq ↔
      IsHarmonicOscillatorSolOn S A (fun t ↦ t • (q t - qStar))
        (fun t ↦ t • dq t + (q t - qStar)) := by
  have h1 := isAGDODE2SolOn_quadObj_iff_isHarmonicOscillatorSolOn_of_subset_Ioi
    (S := interior S) (interior_subset.trans hS) hA qStar fStar q dq
  rwa [hOpen.interior_eq] at h1

/-- **Change-of-variables equivalence on `Set.Ioi 0`** between `AGD-ODE2` on
`quadObj A qStar fStar` and the harmonic oscillator `u'' = -A u`. -/
theorem isAGDODE2SolOn_quadObj_iff_isHarmonicOscillatorSolOn_Ioi {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) (q dq : ℝ → EuclideanSpace ℝ ι) :
    IsAGDODE2SolOn (Ioi 0) (quadObj A qStar fStar) q dq ↔
      IsHarmonicOscillatorSolOn (Ioi 0) A (fun t ↦ t • (q t - qStar))
        (fun t ↦ t • dq t + (q t - qStar)) :=
  isAGDODE2SolOn_quadObj_iff_isHarmonicOscillatorSolOn_of_isOpen isOpen_Ioi Subset.rfl hA qStar
    fStar q dq

/-- **Change-of-variables equivalence on `Set.Ici t₀` (`t₀ > 0`)** between `AGD-ODE2` on
`quadObj A qStar fStar` and the harmonic oscillator `u'' = -A u`. -/
theorem isAGDODE2SolOn_quadObj_iff_isHarmonicOscillatorSolOn_Ici {t₀ : ℝ} (ht₀ : 0 < t₀)
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (qStar : EuclideanSpace ℝ ι) (fStar : ℝ)
    (q dq : ℝ → EuclideanSpace ℝ ι) :
    IsAGDODE2SolOn (Ici t₀) (quadObj A qStar fStar) q dq ↔
      IsHarmonicOscillatorSolOn (Ici t₀) A (fun t ↦ t • (q t - qStar))
        (fun t ↦ t • dq t + (q t - qStar)) :=
  isAGDODE2SolOn_quadObj_iff_isHarmonicOscillatorSolOn_of_subset_Ioi
    (fun _ ht ↦ ht₀.trans_le ht) hA qStar fStar q dq

/-- Conservation (`d/dt = 0`) of `suBoydLyapunov` at `r = 2` along any `AGD-ODE2` trajectory on
`quadObj A qStar fStar` when `A` is symmetric and `S ⊆ Set.Ioi 0`. -/
theorem hasDerivWithinAt_suBoydLyapunov_quadObj_two {S : Set ℝ} (hS : S ⊆ Ioi 0)
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (qStar : EuclideanSpace ℝ ι) (fStar : ℝ)
    {q dq : ℝ → EuclideanSpace ℝ ι}
    (hq : IsAGDODE2SolOn S (quadObj A qStar fStar) q dq) {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt
      (fun s ↦ suBoydLyapunov (quadObj A qStar fStar) qStar fStar 2 s (q s) (dq s)) 0 S t :=
  (hasDerivWithinAt_pendulumEnergy hA
    ((isAGDODE2SolOn_quadObj_iff_isHarmonicOscillatorSolOn_of_subset_Ioi
      hS hA qStar fStar q dq).mp hq) ht).congr
    (fun s _ ↦ suBoydLyapunov_quadObj_two_eq_pendulumEnergy A qStar fStar s (q s) (dq s))
    (suBoydLyapunov_quadObj_two_eq_pendulumEnergy A qStar fStar t (q t) (dq t))

/-- Constancy of `suBoydLyapunov` at `r = 2` along any `AGD-ODE2` trajectory on
`quadObj A qStar fStar` over a convex subset `S ⊆ Set.Ioi 0` when `A` is symmetric. -/
theorem suBoydLyapunov_quadObj_two_eq_of_isAGDODE2SolOn {S : Set ℝ} (hSc : Convex ℝ S)
    (hS : S ⊆ Ioi 0) {A : Matrix ι ι ℝ} (hA : A.IsSymm) (qStar : EuclideanSpace ℝ ι)
    (fStar : ℝ) {q dq : ℝ → EuclideanSpace ℝ ι}
    (hq : IsAGDODE2SolOn S (quadObj A qStar fStar) q dq) {s t : ℝ} (hs : s ∈ S)
    (ht : t ∈ S) :
    suBoydLyapunov (quadObj A qStar fStar) qStar fStar 2 s (q s) (dq s) =
      suBoydLyapunov (quadObj A qStar fStar) qStar fStar 2 t (q t) (dq t) := by
  have hosc := (isAGDODE2SolOn_quadObj_iff_isHarmonicOscillatorSolOn_of_subset_Ioi
    hS hA qStar fStar q dq).mp hq
  rw [suBoydLyapunov_quadObj_two_eq_pendulumEnergy, suBoydLyapunov_quadObj_two_eq_pendulumEnergy]
  exact pendulumEnergy_eq_of_isHarmonicOscillatorSolOn hSc hA hosc hs ht

/-- **`O(1/t^2)` convergence rate of `AGD-ODE2` (`r = 2`) on convex quadratics**: for any
positive semidefinite `A` and any solution `(q, dq)` of
`IsAGDODE2SolOn (Set.Ici t₀) (quadObj A qStar fStar) q dq` with `0 < t₀ ≤ t`,
`quadObj A qStar fStar (q t) - fStar` is bounded above by
`suBoydLyapunov (quadObj A qStar fStar) qStar fStar 2 t₀ (q t₀) (dq t₀) / (2 * t ^ 2)`. -/
theorem quadObj_sub_fStar_le_of_isAGDODE2SolOn {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {q dq : ℝ → EuclideanSpace ℝ ι}
    (hq : IsAGDODE2SolOn (Ici t₀) (quadObj A qStar fStar) q dq) {t : ℝ} (ht : t₀ ≤ t) :
    quadObj A qStar fStar (q t) - fStar ≤
      suBoydLyapunov (quadObj A qStar fStar) qStar fStar 2 t₀ (q t₀) (dq t₀) / (2 * t ^ 2) := by
  have hconst := suBoydLyapunov_quadObj_two_eq_of_isAGDODE2SolOn (convex_Ici t₀)
    (fun _ ↦ ht₀.trans_le) hA.1.isSymm qStar fStar hq ht le_rfl
  rw [suBoydLyapunov_apply] at hconst
  have ht_pos : 0 < t := ht₀.trans_le ht
  rw [le_div_iff₀ (by positivity : 0 < 2 * t ^ 2), mul_comm]
  linarith [sq_nonneg ‖t • dq t + (2 - 1 : ℝ) • (q t - qStar)‖]

end HarmonicOscillatorAndQuadraticRate

/-! ### Su–Boyd–Candès Proposition (`O(1/t^2)` Rate) -/

section SuBoydGeneralConvexRate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Exact derivative identity for the Su–Boyd–Candès Lyapunov function** along any solution
`(q, dq)` of `IsAGDODESolOn S r f q dq` on `S ⊆ Set.Ioi 0` for differentiable `f`:
`d/dt V(t) = 2 * (3 - r) * t * (f (q t) - f qStar) +`
`2 * t * (r - 1) * (f (q t) - f qStar + ⟪gradient f (q t), qStar - q t⟫_ℝ)`. -/
theorem hasDerivWithinAt_suBoydLyapunov {S : Set ℝ} (hS : S ⊆ Ioi 0) {f : E → ℝ}
    (hf : Differentiable ℝ f) {r : ℝ} {q dq : ℝ → E} (hq : IsAGDODESolOn S r f q dq)
    (qStar : E) {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt (fun s ↦ suBoydLyapunov f qStar (f qStar) r s (q s) (dq s))
      (2 * (3 - r) * t * (f (q t) - f qStar) +
        2 * t * (r - 1) * (f (q t) - f qStar + ⟪gradient f (q t), qStar - q t⟫_ℝ)) S t := by
  have ht_ne : t ≠ 0 := (hS ht).ne'
  obtain ⟨hqt, hdqt⟩ := hq t ht
  have hf_comp : HasDerivWithinAt (fun s ↦ f (q s) - f qStar) ⟪gradient f (q t), dq t⟫_ℝ S t := by
    simpa using ((hasFDerivAt_innerSL_gradient hf (q t)).comp_hasDerivWithinAt t
      hqt).sub_const (f qStar)
  have ht2 : HasDerivWithinAt (fun s : ℝ ↦ 2 * s ^ 2) (4 * t) S t :=
    (((hasDerivWithinAt_id t S).pow 2).const_mul 2).congr_deriv (by simp; ring)
  have hw : HasDerivWithinAt (fun s ↦ s • dq s + (r - 1) • (q s - qStar))
      (-(t • gradient f (q t))) S t := by
    refine (((hasDerivWithinAt_id t S).smul hdqt).add
      ((hqt.sub_const qStar).const_smul (r - 1))).congr_deriv ?_
    rw [id_eq, one_smul, smul_sub, smul_smul,
      show t * (-(r / t)) = -r by field_simp [ht_ne], sub_smul, one_smul]
    module
  have hterm2 : HasDerivWithinAt (fun s ↦ ‖s • dq s + (r - 1) • (q s - qStar)‖ ^ 2)
      (-2 * t ^ 2 * ⟪gradient f (q t), dq t⟫_ℝ -
        2 * t * (r - 1) * ⟪gradient f (q t), q t - qStar⟫_ℝ) S t := by
    refine hw.norm_sq.congr_deriv ?_
    rw [inner_neg_right, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm (dq t),
      real_inner_comm (q t - qStar)]
    ring
  refine (((ht2.mul hf_comp).add hterm2).congr
    (fun s _ ↦ suBoydLyapunov_apply f qStar (f qStar) r s (q s) (dq s))
    (suBoydLyapunov_apply f qStar (f qStar) r t (q t) (dq t))).congr_deriv ?_
  rw [show ⟪gradient f (q t), q t - qStar⟫_ℝ = -⟪gradient f (q t), qStar - q t⟫_ℝ by
    rw [← inner_neg_right, neg_sub]]
  ring

private lemma suBoyd_deriv_nonpos_aux {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hf : Differentiable ℝ f) {qStar : E} (hmin : IsMinOn f univ qStar) {r t : ℝ} (hr : 3 ≤ r)
    (ht : 0 < t) (x : E) :
    2 * (3 - r) * t * (f x - f qStar) +
      2 * t * (r - 1) * (f x - f qStar + ⟪gradient f x, qStar - x⟫_ℝ) ≤ 0 := by
  have hf_ge : 0 ≤ f x - f qStar := sub_nonneg.mpr (hmin (mem_univ x))
  have hsupp := hconv.add_inner_le_of_hasFDerivAt (hasFDerivAt_innerSL_gradient hf x) qStar
  have hterm1 : 2 * (3 - r) * t * (f x - f qStar) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.le) hf_ge
  have hterm2 : 2 * t * (r - 1) * (f x - f qStar + ⟪gradient f x, qStar - x⟫_ℝ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by nlinarith [ht.le]) (by linarith)
  linarith

/-- **Nonpositive Lyapunov derivative for `r ≥ 3`**: for convex differentiable `f`, global
minimizer `qStar`, `r ≥ 3`, and any solution `(q, dq)` of `IsAGDODESolOn S r f q dq` on
`S ⊆ Set.Ioi 0`, the derivative of `suBoydLyapunov` is `≤ 0`. -/
theorem hasDerivWithinAt_suBoydLyapunov_nonpos {S : Set ℝ} (hS : S ⊆ Ioi 0) {f : E → ℝ}
    (hconv : ConvexOn ℝ univ f) (hf : Differentiable ℝ f) {qStar : E} (hmin : IsMinOn f univ qStar)
    {r : ℝ} (hr : 3 ≤ r) {q dq : ℝ → E} (hq : IsAGDODESolOn S r f q dq) {t : ℝ}
    (ht : t ∈ S) :
    ∃ d ≤ 0,
      HasDerivWithinAt (fun s ↦ suBoydLyapunov f qStar (f qStar) r s (q s) (dq s)) d S t :=
  ⟨_, suBoyd_deriv_nonpos_aux hconv hf hmin hr (hS ht) (q t),
    hasDerivWithinAt_suBoydLyapunov hS hf hq qStar ht⟩

/-- **Monotonicity (`AntitoneOn`) of the Su–Boyd–Candès Lyapunov function** for `r ≥ 3` on any
convex subset `S ⊆ Set.Ioi 0`. -/
theorem suBoydLyapunov_antitoneOn {S : Set ℝ} (hSc : Convex ℝ S) (hS : S ⊆ Ioi 0) {f : E → ℝ}
    (hconv : ConvexOn ℝ univ f) (hf : Differentiable ℝ f) {qStar : E} (hmin : IsMinOn f univ qStar)
    {r : ℝ} (hr : 3 ≤ r) {q dq : ℝ → E} (hq : IsAGDODESolOn S r f q dq) :
    AntitoneOn (fun s ↦ suBoydLyapunov f qStar (f qStar) r s (q s) (dq s)) S :=
  antitoneOn_of_hasDerivWithinAt_nonpos_convex hSc
    (fun _ hs ↦ hasDerivWithinAt_suBoydLyapunov hS hf hq qStar hs)
    fun _ hs ↦ suBoyd_deriv_nonpos_aux hconv hf hmin hr (hS hs) (q _)

/-- **`O(1/t^2)` convergence rate of `AGD-ODE` for convex differentiable objectives (`r ≥ 3`)**:
for any solution `(q, dq)` of `IsAGDODESolOn (Set.Ici t₀) r f q dq` with `0 < t₀ ≤ t`,
`f (q t) - f qStar ≤ suBoydLyapunov f qStar (f qStar) r t₀ (q t₀) (dq t₀) / (2 * t ^ 2)`. -/
theorem sub_le_suBoydLyapunov_div_two_mul_sq {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hf : Differentiable ℝ f) {qStar : E} (hmin : IsMinOn f univ qStar) {r : ℝ} (hr : 3 ≤ r)
    {t₀ : ℝ} (ht₀ : 0 < t₀) {q dq : ℝ → E} (hq : IsAGDODESolOn (Ici t₀) r f q dq)
    {t : ℝ} (ht : t₀ ≤ t) :
    f (q t) - f qStar ≤
      suBoydLyapunov f qStar (f qStar) r t₀ (q t₀) (dq t₀) / (2 * t ^ 2) := by
  have hle : suBoydLyapunov f qStar (f qStar) r t (q t) (dq t) ≤
      suBoydLyapunov f qStar (f qStar) r t₀ (q t₀) (dq t₀) :=
    suBoydLyapunov_antitoneOn (convex_Ici t₀) (fun _ ↦ ht₀.trans_le)
      hconv hf hmin hr hq le_rfl ht ht
  rw [suBoydLyapunov_apply] at hle
  have ht_pos : 0 < t := ht₀.trans_le ht
  rw [le_div_iff₀ (by positivity : 0 < 2 * t ^ 2), mul_comm]
  linarith [sq_nonneg ‖t • dq t + (r - 1) • (q t - qStar)‖]

/-- **`O(1/t^2)` convergence rate of `AGD-ODE` for convex `L`-smooth objectives (`r ≥ 3`)**:
direct specialization of `sub_le_suBoydLyapunov_div_two_mul_sq` under
`TauCeti.HasLipschitzGrad L f (gradient f)`. -/
theorem sub_le_suBoydLyapunov_div_two_mul_sq_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) {qStar : E}
    (hmin : IsMinOn f univ qStar) {r : ℝ} (hr : 3 ≤ r) {t₀ : ℝ} (ht₀ : 0 < t₀) {q dq : ℝ → E}
    (hq : IsAGDODESolOn (Ici t₀) r f q dq) {t : ℝ} (ht : t₀ ≤ t) :
    f (q t) - f qStar ≤
      suBoydLyapunov f qStar (f qStar) r t₀ (q t₀) (dq t₀) / (2 * t ^ 2) :=
  sub_le_suBoydLyapunov_div_two_mul_sq hconv (fun x ↦ (hsmooth.hasFDerivAt x).differentiableAt)
    hmin hr ht₀ hq ht

omit [CompleteSpace E] in
private lemma tendsto_suBoydLyapunov_nhdsGT_zero {f : E → ℝ} (hf_cont : Continuous f)
    (qStar : E) (fStar r : ℝ) {q dq : ℝ → E} (hq_cont : ContinuousOn q (Ici 0))
    (hdq_lim : Tendsto (fun s : ℝ ↦ s • dq s) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s ↦ suBoydLyapunov f qStar fStar r s (q s) (dq s)) (𝓝[>] 0)
      (𝓝 ((r - 1) ^ 2 * ‖q 0 - qStar‖ ^ 2)) := by
  have hq0_lim : Tendsto q (𝓝[>] 0) (𝓝 (q 0)) :=
    (hq_cont 0 self_mem_Ici).mono Ioi_subset_Ici_self
  have hfq_lim : Tendsto (fun s : ℝ ↦ f (q s) - fStar) (𝓝[>] 0) (𝓝 (f (q 0) - fStar)) :=
    ((hf_cont.tendsto (q 0)).comp hq0_lim).sub tendsto_const_nhds
  have ht2_lim : Tendsto (fun s : ℝ ↦ 2 * s ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun s : ℝ ↦ 2 * s ^ 2) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1_lim : Tendsto (fun s : ℝ ↦ 2 * s ^ 2 * (f (q s) - fStar)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht2_lim.mul hfq_lim
  have hw_lim : Tendsto (fun s : ℝ ↦ s • dq s + (r - 1) • (q s - qStar)) (𝓝[>] 0)
      (𝓝 ((r - 1) • (q 0 - qStar))) := by
    simpa using hdq_lim.add ((hq0_lim.sub tendsto_const_nhds).const_smul (r - 1))
  have h2_lim : Tendsto (fun s : ℝ ↦ ‖s • dq s + (r - 1) • (q s - qStar)‖ ^ 2) (𝓝[>] 0)
      (𝓝 ((r - 1) ^ 2 * ‖q 0 - qStar‖ ^ 2)) := by
    rw [← show ‖(r - 1) • (q 0 - qStar)‖ ^ 2 = (r - 1) ^ 2 * ‖q 0 - qStar‖ ^ 2 by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]]
    exact hw_lim.norm.pow 2
  simpa [suBoydLyapunov_apply] using h1_lim.add h2_lim

/-- **Limit `t₀ → 0+` `O(1/t^2)` rate of `AGD-ODE` (`r ≥ 3`)**: if `(q, dq)` solves `AGD-ODE` on
`Set.Ioi 0`, `q` is continuous on `Set.Ici 0`, and `s ↦ s • dq s` vanishes as `s → 0+`, then
`f (q t) - f qStar ≤ (r - 1) ^ 2 * ‖q 0 - qStar‖ ^ 2 / (2 * t ^ 2)` for all `t > 0`. -/
theorem sub_le_sq_mul_norm_sq_div_two_mul_sq_of_tendsto_zero {f : E → ℝ}
    (hconv : ConvexOn ℝ univ f) (hf : Differentiable ℝ f) {qStar : E} (hmin : IsMinOn f univ qStar)
    {r : ℝ} (hr : 3 ≤ r) {q dq : ℝ → E} (hq_cont : ContinuousOn q (Ici 0))
    (hdq_lim : Tendsto (fun s : ℝ ↦ s • dq s) (𝓝[>] 0) (𝓝 0))
    (hq : IsAGDODESolOn (Ioi 0) r f q dq) {t : ℝ} (ht : 0 < t) :
    f (q t) - f qStar ≤ (r - 1) ^ 2 * ‖q 0 - qStar‖ ^ 2 / (2 * t ^ 2) := by
  have hanti : AntitoneOn (fun s ↦ suBoydLyapunov f qStar (f qStar) r s (q s) (dq s)) (Ioi 0) :=
    suBoydLyapunov_antitoneOn (convex_Ioi 0) Subset.rfl hconv hf hmin hr hq
  have hV_lim := tendsto_suBoydLyapunov_nhdsGT_zero hf.continuous qStar (f qStar) r hq_cont hdq_lim
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0,
      suBoydLyapunov f qStar (f qStar) r t (q t) (dq t) ≤
        suBoydLyapunov f qStar (f qStar) r s (q s) (dq s) := by
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs using hanti hs.1 ht hs.2.le
  have hV_le := ge_of_tendsto hV_lim hev
  rw [suBoydLyapunov_apply] at hV_le
  rw [le_div_iff₀ (by positivity : 0 < 2 * t ^ 2), mul_comm]
  linarith [sq_nonneg ‖t • dq t + (r - 1) • (q t - qStar)‖]

/-- **Limit `t₀ → 0+` `O(1/t^2)` rate of `AGD-ODE2` (`r = 2`) on convex quadratics**: if `(q, dq)`
solves `AGD-ODE2` on `Set.Ioi 0`, `q` is continuous on `Set.Ici 0`, and `s ↦ s • dq s` vanishes as
`s → 0+`, then `quadObj A qStar fStar (q t) - fStar ≤ ‖q 0 - qStar‖ ^ 2 / (2 * t ^ 2)` for all
`t > 0`. -/
theorem quadObj_sub_fStar_le_norm_sq_div_two_mul_sq_of_isAGDODE2SolOn
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) {q dq : ℝ → EuclideanSpace ℝ ι}
    (hq_cont : ContinuousOn q (Ici 0))
    (hdq_lim : Tendsto (fun s : ℝ ↦ s • dq s) (𝓝[>] 0) (𝓝 0))
    (hq : IsAGDODE2SolOn (Ioi 0) (quadObj A qStar fStar) q dq) {t : ℝ} (ht : 0 < t) :
    quadObj A qStar fStar (q t) - fStar ≤ ‖q 0 - qStar‖ ^ 2 / (2 * t ^ 2) := by
  have hV_lim := tendsto_suBoydLyapunov_nhdsGT_zero
    (differentiable_quadObj A qStar fStar).continuous qStar fStar 2 hq_cont hdq_lim
  have hV_const : Tendsto
      (fun s ↦ suBoydLyapunov (quadObj A qStar fStar) qStar fStar 2 s (q s) (dq s)) (𝓝[>] 0)
      (𝓝 (suBoydLyapunov (quadObj A qStar fStar) qStar fStar 2 t (q t) (dq t))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact suBoydLyapunov_quadObj_two_eq_of_isAGDODE2SolOn (convex_Ioi 0) Subset.rfl hA.1.isSymm
      qStar fStar hq ht hs
  have hV_eq : suBoydLyapunov (quadObj A qStar fStar) qStar fStar 2 t (q t) (dq t) =
      ‖q 0 - qStar‖ ^ 2 := by
    have h := tendsto_nhds_unique hV_const hV_lim
    linarith
  rw [suBoydLyapunov_apply] at hV_eq
  rw [le_div_iff₀ (by positivity : 0 < 2 * t ^ 2), mul_comm]
  linarith [sq_nonneg ‖t • dq t + (2 - 1 : ℝ) • (q t - qStar)‖]

end SuBoydGeneralConvexRate

/-! ### Non-Degenerate `Fin 2` Joint-Hypothesis Witnesses -/

section FinTwoWitnesses

private lemma posSemidef_diag_two_one :
    (Matrix.diagonal (![2, 1] : Fin 2 → ℝ)).PosSemidef :=
  Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num

private lemma fin_two_ones_ne_zero :
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1) ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
  simp at h0

/-- Unconditional non-degenerate `Fin 2` witness for `GD-ODE` existence and `O(1/t)` decay on
`quadObj (Matrix.diagonal ![2, 1]) 0 0` from `q₀ = single 0 1 + single 1 1 ≠ 0`. -/
theorem exists_gdODE_rate_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := quadObj A 0 0
    let q₀ : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    q₀ ≠ 0 ∧ ∃ q : ℝ → EuclideanSpace ℝ (Fin 2),
      IsGDODESolOn (Ici 0) f q ∧ q 0 = q₀ ∧ ∀ t > 0, f (q t) - 0 ≤ ‖q₀‖ ^ 2 / (2 * t) := by
  dsimp only
  have hA := posSemidef_diag_two_one
  have hsmooth := hasLipschitzGrad_quadObj hA 0 0
  obtain ⟨q, _, hq0, hq⟩ := exists_isGDODESolOn_Ici_of_hasLipschitzGrad hsmooth
    (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
  refine ⟨fin_two_ones_ne_zero, q, hq, hq0, fun t ht ↦ ?_⟩
  have hle := sub_le_norm_sq_div_two_mul_of_isGDODESolOn
    (convexOn_quadObj hA 0 0) (differentiable_quadObj _ 0 0) hq 0 ht
  simpa only [quadObj_self, hq0, sub_zero] using hle

/-- Unconditional non-degenerate `Fin 2` witness for global `AGD-ODE` (`r = 3`) existence on
`Set.Ici 1` and `O(1/t^2)` decay on `quadObj (Matrix.diagonal ![2, 1]) 0 0` from
`q₀ = single 0 1 + single 1 1 ≠ 0`, `dq₀ = 0`. -/
theorem exists_agdODE_rate_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := quadObj A 0 0
    let q₀ : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    q₀ ≠ 0 ∧ ∃ q dq : ℝ → EuclideanSpace ℝ (Fin 2),
      IsAGDODESolOn (Ici 1) 3 f q dq ∧ q 1 = q₀ ∧ dq 1 = 0 ∧
      ∀ t ≥ 1, f (q t) - 0 ≤ suBoydLyapunov f 0 0 3 1 q₀ 0 / (2 * t ^ 2) := by
  dsimp only
  have hA := posSemidef_diag_two_one
  have hsmooth := hasLipschitzGrad_quadObj hA 0 0
  obtain ⟨q, dq, _, _, hq1, hdq1, hq⟩ := exists_isAGDODESolOn_Ici_of_hasLipschitzGrad hsmooth
    3 zero_lt_one (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) 0
  refine ⟨fin_two_ones_ne_zero, q, dq, hq, hq1, hdq1, fun t ht ↦ ?_⟩
  have hle := sub_le_suBoydLyapunov_div_two_mul_sq_of_hasLipschitzGrad
    (convexOn_quadObj hA 0 0) hsmooth (isMinOn_quadObj_of_posSemidef hA 0 0)
    (le_refl 3) zero_lt_one hq ht
  simpa only [quadObj_self, hq1, hdq1, sub_zero] using hle

/-- Unconditional non-degenerate `Fin 2` witness for global `AGD-ODE2` (`r = 2`) existence on
`Set.Ici 1` and quadratic `O(1/t^2)` decay on `quadObj (Matrix.diagonal ![2, 1]) 0 0` from
`q₀ = single 0 1 + single 1 1 ≠ 0`, `dq₀ = 0`. -/
theorem exists_agdODE2_quadObj_rate_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := quadObj A 0 0
    let q₀ : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    q₀ ≠ 0 ∧ ∃ q dq : ℝ → EuclideanSpace ℝ (Fin 2),
      IsAGDODE2SolOn (Ici 1) f q dq ∧ q 1 = q₀ ∧ dq 1 = 0 ∧
      ∀ t ≥ 1, f (q t) - 0 ≤ suBoydLyapunov f 0 0 2 1 q₀ 0 / (2 * t ^ 2) := by
  dsimp only
  have hA := posSemidef_diag_two_one
  have hsmooth := hasLipschitzGrad_quadObj hA 0 0
  obtain ⟨q, dq, _, _, hq1, hdq1, hq⟩ := exists_isAGDODESolOn_Ici_of_hasLipschitzGrad hsmooth
    2 zero_lt_one (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) 0
  have hq2 : IsAGDODE2SolOn (Ici 1) (quadObj (Matrix.diagonal ![2, 1]) 0 0) q dq :=
    (isAGDODE2SolOn_iff_isAGDODESolOn _ _ _ _).mpr hq
  refine ⟨fin_two_ones_ne_zero, q, dq, hq2, hq1, hdq1, fun t ht ↦ ?_⟩
  have hle := quadObj_sub_fStar_le_of_isAGDODE2SolOn hA 0 0 zero_lt_one hq2 ht
  simpa only [hq1, hdq1, sub_zero] using hle

end FinTwoWitnesses

end Papers.arxiv_2301_05799

end
